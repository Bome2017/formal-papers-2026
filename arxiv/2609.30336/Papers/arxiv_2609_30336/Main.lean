module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Zhan, Mei Lu, and Xiamiao Zhao,
   "The second-order term for the largest r-fork-free families", arXiv:2609.30336 (v1),
   https://arxiv.org/abs/2609.30336. Original paper copyright (c) 2026 Yiyan Zhan, Mei Lu, and
   Xiamiao Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2609_30336.Averaging
public import Papers.arxiv_2609_30336.Growth

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems for the Second-Order Term of $\mathrm{La}(n, V_r)$

This module formalizes all main theorems from Section 1 (`\label{thm:sperner}`, and
`\label{thm:main}`) and Section 4 of Yiyan Zhan,
Mei Lu, and Xiamiao Zhao, *The second-order term for the largest $r$-fork-free families*
(`arXiv:2609.30336v1`):

1. **Sperner's theorem**: `sperner_antichain` and
   `sperner_middle_layer_attains`.
2. **Katona–Tarján bounds for $r = 2$**: `katonaTarjan_two_fork_bounds`.
3. **Thanh and De Bonis–Katona bounds for $r \ge 2$**:
   `thanh_deBonisKatona_bounds` and `thanh_deBonisKatona_liminf_limsup`.
4. **Main theorem**: `tendsto_mul_div_choose_sub_one_forkFreeEx`,
   `forkFreeEx_asymptotic_second_order`, and `forkFreeEx_sub_main_isLittleO`, establishing
   $\mathrm{La}(n, V_r) = M_n (1 + \frac{2(r - 1)}{n} + o(n^{-1}))$ for every fixed $r \ge 2$.
5. **Concrete intended-domain witness**: `exists_forkFamily_beats_sperner_eight`, exhibiting a
   $2$-fork-free family $\mathcal{F}_a([4], X)$ on $\mathrm{Fin}\,8$ strictly larger than
   $\binom{8}{4} = 70$.

## Main declarations

- `Papers.arxiv_2609_30336.sperner_antichain`,
  `Papers.arxiv_2609_30336.sperner_middle_layer_attains`:
  Theorem 1.1.
- `Papers.arxiv_2609_30336.katonaTarjan_two_fork_bounds`:
  Theorem 1.2.
- `Papers.arxiv_2609_30336.thanh_deBonisKatona_bounds`,
  `Papers.arxiv_2609_30336.thanh_deBonisKatona_liminf_limsup`:
  Theorem 1.3.
- `Papers.arxiv_2609_30336.tendsto_mul_div_choose_sub_one_forkFreeEx`,
  `Papers.arxiv_2609_30336.forkFreeEx_asymptotic_second_order`,
  `Papers.arxiv_2609_30336.forkFreeEx_sub_main_isLittleO`:
  Theorem 1.4.
- `Papers.arxiv_2609_30336.exists_forkFamily_beats_sperner_eight`:
  concrete non-vacuity witness on $\mathrm{Fin}\,8$ for $r = 2$, $\boldsymbol{m} = [4]$.

## Source correspondence

From `main.tex` (`arXiv:2609.30336v1`):

- `\label{thm:sperner}` (lines 62–69): `Papers.arxiv_2609_30336.sperner_antichain`,
  `Papers.arxiv_2609_30336.sperner_middle_layer_attains`.
- `\label{thm:two-fork}` (lines 87–93): `Papers.arxiv_2609_30336.katonaTarjan_two_fork_bounds`.
- `\label{thm:known}` (lines 99–106 & 151–157):
  `Papers.arxiv_2609_30336.thanh_deBonisKatona_bounds`,
  `Papers.arxiv_2609_30336.thanh_deBonisKatona_liminf_limsup`.
- `\label{thm:main}` (lines 161–167 & 747–780):
  `Papers.arxiv_2609_30336.tendsto_mul_div_choose_sub_one_forkFreeEx`,
  `Papers.arxiv_2609_30336.forkFreeEx_asymptotic_second_order`,
  `Papers.arxiv_2609_30336.forkFreeEx_sub_main_isLittleO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30336

open Asymptotics Filter Finset Function

/-! ### Background theorems -/

section BackgroundTheorems

/-- Sperner's antichain upper bound: if $\mathcal{F} \subseteq 2^{\mathrm{Fin}\,n}$ is an antichain
under subset inclusion, then $|\mathcal{F}| \le \binom{n}{\lfloor n / 2 \rfloor}$. -/
theorem sperner_antichain {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n)))) :
    #ℱ ≤ n.choose (n / 2) := by
  simpa using IsAntichain.sperner hℱ

/-- Equality attainment in Sperner's bound: the middle layer
$\binom{\mathrm{Fin}\,n}{\lfloor n / 2 \rfloor}$ is an antichain of cardinality
$\binom{n}{\lfloor n / 2 \rfloor}$. -/
theorem sperner_middle_layer_attains (n : ℕ) :
    IsAntichain (· ⊆ ·)
        (((univ : Finset (Fin n)).powersetCard (n / 2) : Finset (Finset (Fin n))) :
          Set (Finset (Fin n))) ∧
      #((univ : Finset (Fin n)).powersetCard (n / 2)) = n.choose (n / 2) := by
  refine ⟨?_, by simp⟩
  intro s hs t ht hne hsub
  rw [mem_coe, mem_powersetCard_univ] at hs ht
  exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))

/-- Katona and Tarján's bounds on $\mathrm{La}(n, V_2)$: as $n \to \infty$,
$M_n (1 + \frac{1}{n} + O(n^{-2})) \le \mathrm{La}(n, V_2)$, and for every $n \ge 1$,
$\mathrm{La}(n, V_2) \le M_n (1 + \frac{2}{n})$. -/
theorem katonaTarjan_two_fork_bounds :
    (∃ g : ℕ → ℝ,
      IsBigO atTop g (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) ∧
      ∀ᶠ n : ℕ in atTop,
        (n.choose (n / 2) : ℝ) * (1 + 1 / (n : ℝ) + g n) ≤ (Finset.forkFreeEx n 2 : ℝ)) ∧
    ∀ {n : ℕ}, 1 ≤ n →
      (Finset.forkFreeEx n 2 : ℝ) ≤ (n.choose (n / 2) : ℝ) * (1 + 2 / (n : ℝ)) := by
  refine ⟨⟨fun n : ℕ ↦ -2 / (n : ℝ) ^ 2, ?_, ?_⟩, fun hn ↦ Finset.forkFreeEx_two_le hn⟩
  · refine IsBigO.of_bound 2 (Eventually.of_forall fun n : ℕ ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_neg, abs_two]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hkt := Finset.katonaTarjan_lower_le_forkFreeEx_two hn
    have heq : 1 + 1 / (n : ℝ) + -2 / (n : ℝ) ^ 2 = 1 + 1 / (n : ℝ) - 2 / (n : ℝ) ^ 2 := by ring
    rwa [heq]

/-- Thanh and De Bonis–Katona bounds on $\mathrm{La}(n, V_r)$: for every fixed integer $r \ge 2$,
as $n \to \infty$,
$M_n (1 + \frac{r - 1}{n} + O_r(n^{-2})) \le \mathrm{La}(n, V_r) \le
M_n (1 + \frac{2(r - 1)}{n} + O_r(n^{-2}))$. -/
theorem thanh_deBonisKatona_bounds {r : ℕ} (hr : 2 ≤ r) :
    ∃ (g₁ g₂ : ℕ → ℝ),
      IsBigO atTop g₁ (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) ∧
      IsBigO atTop g₂ (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) ∧
      ∀ᶠ n : ℕ in atTop,
        (n.choose (n / 2) : ℝ) * (1 + ((r : ℝ) - 1) / (n : ℝ) + g₁ n) ≤
            (Finset.forkFreeEx n r : ℝ) ∧
          (Finset.forkFreeEx n r : ℝ) ≤
            (n.choose (n / 2) : ℝ) * (1 + 2 * ((r : ℝ) - 1) / (n : ℝ) + g₂ n) := by
  let g₁ : ℕ → ℝ := fun n ↦ -((r : ℝ) * ((r : ℝ) - 1)) / (n : ℝ) ^ 2
  let g₂ : ℕ → ℝ := fun n ↦ 8 * ((r : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2
  have hr1_nonneg : 0 ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  refine ⟨g₁, g₂, ?_, ?_, ?_⟩
  · refine IsBigO.of_bound ((r : ℝ) * ((r : ℝ) - 1)) (Eventually.of_forall fun n : ℕ ↦ ?_)
    dsimp [g₁]
    rw [div_eq_mul_inv, abs_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg r) hr1_nonneg)]
  · refine IsBigO.of_bound (8 * ((r : ℝ) - 1) ^ 2) (Eventually.of_forall fun n : ℕ ↦ ?_)
    dsimp [g₂]
    rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (by positivity)]
  · filter_upwards [eventually_ge_atTop (4 * (r - 1) + 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlow : (n.choose (n / 2) : ℝ) * (1 + ((r : ℝ) - 1) / (n : ℝ) + g₁ n) ≤
        (Finset.forkFreeEx n r : ℝ) := by
      have hth := Finset.thanh_lower_le_forkFreeEx (by omega : 1 ≤ n) hr
      have heq : 1 + ((r : ℝ) - 1) / (n : ℝ) + g₁ n =
          1 + ((r : ℝ) - 1) / (n : ℝ) - (r : ℝ) * ((r : ℝ) - 1) / (n : ℝ) ^ 2 := by
        dsimp [g₁]
        ring
      rwa [heq]
    have hdbk := Finset.forkFreeEx_le_deBonisKatona (n := n) hr (by omega)
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have hn_ge : 4 * ((r : ℝ) - 1) + 1 ≤ (n : ℝ) := by
      have hcast : ((4 * (r - 1) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      push_cast [hr1_cast] at hcast
      exact hcast
    have hsub_pos : (0 : ℝ) < (n : ℝ) - 2 * ((r : ℝ) - 1) := by linarith
    have hhalf_le : (n : ℝ) / 2 ≤ (n : ℝ) - 2 * ((r : ℝ) - 1) := by linarith
    have hfrac_le :
        1 + 2 * ((r : ℝ) - 1) / ((n : ℝ) - 2 * ((r : ℝ) - 1)) ≤
          1 + 2 * ((r : ℝ) - 1) / (n : ℝ) + g₂ n := by
      have hdiff_eq :
          2 * ((r : ℝ) - 1) / ((n : ℝ) - 2 * ((r : ℝ) - 1)) - 2 * ((r : ℝ) - 1) / (n : ℝ) =
            (4 * ((r : ℝ) - 1) ^ 2) / ((n : ℝ) * ((n : ℝ) - 2 * ((r : ℝ) - 1))) := by
        field_simp [hn_pos.ne', hsub_pos.ne']
        ring
      have hden_ge : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) - 2 * ((r : ℝ) - 1)) := by
        have hmul := mul_le_mul_of_nonneg_left hhalf_le hn_pos.le
        linarith [show (n : ℝ) * ((n : ℝ) / 2) = (n : ℝ) ^ 2 / 2 by ring]
      have hquot_le :
          (4 * ((r : ℝ) - 1) ^ 2) / ((n : ℝ) * ((n : ℝ) - 2 * ((r : ℝ) - 1))) ≤ g₂ n := by
        dsimp [g₂]
        rw [div_le_div_iff₀ (mul_pos hn_pos hsub_pos) (sq_pos_of_pos hn_pos)]
        have hnonneg : 0 ≤ 4 * ((r : ℝ) - 1) ^ 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hden_ge hnonneg
        linarith [show 4 * ((r : ℝ) - 1) ^ 2 * ((n : ℝ) ^ 2 / 2) =
          2 * ((r : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 by ring,
          show (0 : ℝ) ≤ 6 * ((r : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2 by positivity]
      linarith
    have hup : (Finset.forkFreeEx n r : ℝ) ≤
        (n.choose (n / 2) : ℝ) * (1 + 2 * ((r : ℝ) - 1) / (n : ℝ) + g₂ n) :=
      hdbk.trans (mul_le_mul_of_nonneg_left hfrac_le (Nat.cast_nonneg _))
    exact ⟨hlow, hup⟩

/-- Normalized limit-inferior and limit-superior bounds for $r \ge 2$:
$1 \le \liminf_{n \to \infty} \frac{n(\mathrm{La}(n, V_r) - M_n)}{(r - 1)M_n}$ and
$\limsup_{n \to \infty} \frac{n(\mathrm{La}(n, V_r) - M_n)}{(r - 1)M_n} \le 2$. -/
theorem thanh_deBonisKatona_liminf_limsup {r : ℕ} (hr : 2 ≤ r) :
    1 ≤ Filter.liminf (fun n : ℕ ↦
          (n : ℝ) * ((Finset.forkFreeEx n r : ℝ) - (n.choose (n / 2) : ℝ)) /
            (((r : ℝ) - 1) * (n.choose (n / 2) : ℝ))) atTop ∧
      Filter.limsup (fun n : ℕ ↦
          (n : ℝ) * ((Finset.forkFreeEx n r : ℝ) - (n.choose (n / 2) : ℝ)) /
            (((r : ℝ) - 1) * (n.choose (n / 2) : ℝ))) atTop ≤ 2 := by
  let f : ℕ → ℝ := fun n ↦
    (n : ℝ) * ((Finset.forkFreeEx n r : ℝ) - (n.choose (n / 2) : ℝ)) /
      (((r : ℝ) - 1) * (n.choose (n / 2) : ℝ))
  obtain ⟨g₁, g₂, hg₁, hg₂, hbounds⟩ := thanh_deBonisKatona_bounds hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  have hev_sand : ∀ᶠ n : ℕ in atTop,
      1 + (n : ℝ) * g₁ n / ((r : ℝ) - 1) ≤ f n ∧
        f n ≤ 2 + (n : ℝ) * g₂ n / ((r : ℝ) - 1) := by
    filter_upwards [hbounds, eventually_ge_atTop 1] with n ⟨hlow, hup⟩ hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hM_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    have hden_pos : (0 : ℝ) < ((r : ℝ) - 1) * (n.choose (n / 2) : ℝ) := mul_pos hr1_pos hM_pos
    refine ⟨?_, ?_⟩
    · dsimp [f]
      rw [le_div_iff₀ hden_pos]
      have hmul : (n : ℝ) * ((n.choose (n / 2) : ℝ) * (1 + ((r : ℝ) - 1) / (n : ℝ) + g₁ n)) ≤
          (n : ℝ) * (Finset.forkFreeEx n r : ℝ) :=
        mul_le_mul_of_nonneg_left hlow hn_pos.le
      have halg :
          (1 + (n : ℝ) * g₁ n / ((r : ℝ) - 1)) * (((r : ℝ) - 1) * (n.choose (n / 2) : ℝ)) =
            (n : ℝ) * ((n.choose (n / 2) : ℝ) * (1 + ((r : ℝ) - 1) / (n : ℝ) + g₁ n)) -
              (n : ℝ) * (n.choose (n / 2) : ℝ) := by
        field_simp [hn_pos.ne', hr1_pos.ne']
        ring
      linarith
    · dsimp [f]
      rw [div_le_iff₀ hden_pos]
      have hmul : (n : ℝ) * (Finset.forkFreeEx n r : ℝ) ≤
          (n : ℝ) * ((n.choose (n / 2) : ℝ) * (1 + 2 * ((r : ℝ) - 1) / (n : ℝ) + g₂ n)) :=
        mul_le_mul_of_nonneg_left hup hn_pos.le
      have halg :
          (2 + (n : ℝ) * g₂ n / ((r : ℝ) - 1)) * (((r : ℝ) - 1) * (n.choose (n / 2) : ℝ)) =
            (n : ℝ) * ((n.choose (n / 2) : ℝ) * (1 + 2 * ((r : ℝ) - 1) / (n : ℝ) + g₂ n)) -
              (n : ℝ) * (n.choose (n / 2) : ℝ) := by
        field_simp [hn_pos.ne', hr1_pos.ne']
        ring
      linarith
  have htend_g1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * g₁ n / ((r : ℝ) - 1)) atTop (nhds 0) := by
    obtain ⟨C, hC⟩ := hg₁.bound
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (C / (((r : ℝ) - 1) * ε))
    rw [← Filter.eventually_atTop]
    filter_upwards [hC, eventually_ge_atTop (max N 1)] with n hCn hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos (sq_pos_of_pos hn_pos)] at hCn
    rw [Real.dist_eq, sub_zero, abs_div, abs_mul, abs_of_pos hn_pos, abs_of_pos hr1_pos]
    have hng : (n : ℝ) * |g₁ n| ≤ C / (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hCn hn_pos.le
      calc (n : ℝ) * |g₁ n| ≤ (n : ℝ) * (C * ((n : ℝ) ^ 2)⁻¹) := this
        _ = C / (n : ℝ) := by field_simp [hn_pos.ne']
    have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left N 1).trans hn)
    have hC_lt : C / (((r : ℝ) - 1) * ε) < (n : ℝ) := hN.trans_le hnN
    rw [div_lt_iff₀ hr1_pos]
    have hmul := (div_lt_iff₀ (mul_pos hr1_pos hε)).mp hC_lt
    have hC_div : C / (n : ℝ) < ((r : ℝ) - 1) * ε := by
      rw [div_lt_iff₀ hn_pos]
      linarith
    linarith
  have htend_g2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * g₂ n / ((r : ℝ) - 1)) atTop (nhds 0) := by
    obtain ⟨C, hC⟩ := hg₂.bound
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (C / (((r : ℝ) - 1) * ε))
    rw [← Filter.eventually_atTop]
    filter_upwards [hC, eventually_ge_atTop (max N 1)] with n hCn hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos (sq_pos_of_pos hn_pos)] at hCn
    rw [Real.dist_eq, sub_zero, abs_div, abs_mul, abs_of_pos hn_pos, abs_of_pos hr1_pos]
    have hng : (n : ℝ) * |g₂ n| ≤ C / (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hCn hn_pos.le
      calc (n : ℝ) * |g₂ n| ≤ (n : ℝ) * (C * ((n : ℝ) ^ 2)⁻¹) := this
        _ = C / (n : ℝ) := by field_simp [hn_pos.ne']
    have hnN : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left N 1).trans hn)
    have hC_lt : C / (((r : ℝ) - 1) * ε) < (n : ℝ) := hN.trans_le hnN
    rw [div_lt_iff₀ hr1_pos]
    have hmul := (div_lt_iff₀ (mul_pos hr1_pos hε)).mp hC_lt
    have hC_div : C / (n : ℝ) < ((r : ℝ) - 1) * ε := by
      rw [div_lt_iff₀ hn_pos]
      linarith
    linarith
  have hcob_ge : IsCoboundedUnder (· ≥ ·) atTop f := by
    refine IsBoundedUnder.isCoboundedUnder_ge ⟨3, ?_⟩
    rw [Filter.eventually_map]
    have hmem : Set.Iio (1 : ℝ) ∈ nhds (0 : ℝ) := Iio_mem_nhds zero_lt_one
    filter_upwards [hev_sand, htend_g2.eventually hmem] with n ⟨_, hhi⟩ hg
    have : (n : ℝ) * g₂ n / ((r : ℝ) - 1) < 1 := hg
    linarith
  have hcob_le : IsCoboundedUnder (· ≤ ·) atTop f := by
    refine IsBoundedUnder.isCoboundedUnder_le ⟨0, ?_⟩
    rw [Filter.eventually_map]
    have hmem : Set.Ioi (-1 : ℝ) ∈ nhds (0 : ℝ) := Ioi_mem_nhds (by norm_num)
    filter_upwards [hev_sand, htend_g1.eventually hmem] with n ⟨hlo, _⟩ hg
    have : -1 < (n : ℝ) * g₁ n / ((r : ℝ) - 1) := hg
    linarith
  have h1 : 1 ≤ Filter.liminf f atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n : ℕ in atTop, 1 - ε ≤ f n := by
      have hmem : Set.Ioi (-ε) ∈ nhds (0 : ℝ) := Ioi_mem_nhds (neg_lt_zero.mpr hε)
      filter_upwards [hev_sand, htend_g1.eventually hmem] with n ⟨hlo, _⟩ hg
      have : -ε < (n : ℝ) * g₁ n / ((r : ℝ) - 1) := hg
      linarith
    have hle := Filter.le_liminf_of_le hcob_ge hev
    linarith
  have h2 : Filter.limsup f atTop ≤ 2 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n : ℕ in atTop, f n ≤ 2 + ε := by
      have hmem : Set.Iio ε ∈ nhds (0 : ℝ) := Iio_mem_nhds hε
      filter_upwards [hev_sand, htend_g2.eventually hmem] with n ⟨_, hhi⟩ hg
      have : (n : ℝ) * g₂ n / ((r : ℝ) - 1) < ε := hg
      linarith
    exact Filter.limsup_le_of_le hcob_le hev
  exact ⟨h1, h2⟩

end BackgroundTheorems

/-! ### Main theorem (`\label{thm:main}`, `main.tex` lines 161–167 & 747–780) -/

section MainTheorem

/-- Exact second-order limit for $r$-fork-free set families: for every fixed integer $r \ge 2$,
$\lim_{n \to \infty} n \left(\frac{\mathrm{La}(n, V_r)}{M_n} - 1\right) = 2(r - 1)$. -/
theorem tendsto_mul_div_choose_sub_one_forkFreeEx {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) * ((Finset.forkFreeEx n r : ℝ) / (n.choose (n / 2) : ℝ) - 1))
      atTop (nhds (2 * ((r : ℝ) - 1))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, _, hm, hcoeff_gt⟩ := exists_tuple_forkTupleCoeff_gt hr (half_pos hε)
  obtain ⟨K, _, N, hN_ge, hprop⟩ := exists_card_forkFamily_ge_coeff hr hm
  obtain ⟨N_err, hN_err⟩ := exists_nat_gt (2 * K / ε)
  obtain ⟨N_up, hN_up⟩ := exists_nat_gt (8 * ((r : ℝ) - 1) ^ 2 / ε)
  let N₀ := max (max N (4 * (r - 1) + 1)) (max N_err N_up)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn_N : N ≤ n := ((le_max_left N _).trans (le_max_left _ _)).trans hn
  have hn_4r : 4 * (r - 1) + 1 ≤ n := ((le_max_right N _).trans (le_max_left _ _)).trans hn
  have hn_Nerr : N_err ≤ n := ((le_max_left N_err N_up).trans (le_max_right _ _)).trans hn
  have hn_Nup : N_up ≤ n := ((le_max_right N_err N_up).trans (le_max_right _ _)).trans hn
  have hn_pos_nat : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hM_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  -- Upper bound from De Bonis–Katona
  have hdbk := Finset.forkFreeEx_le_deBonisKatona (n := n) hr (by omega)
  have hdiv_up : (Finset.forkFreeEx n r : ℝ) / (n.choose (n / 2) : ℝ) - 1 ≤
      2 * ((r : ℝ) - 1) / ((n : ℝ) - 2 * ((r : ℝ) - 1)) := by
    have := (div_le_iff₀' hM_pos).mpr hdbk
    linarith
  have hn_ge_4r : 4 * ((r : ℝ) - 1) + 1 ≤ (n : ℝ) := by
    have hcast : ((4 * (r - 1) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_4r
    push_cast [hr1_cast] at hcast
    exact hcast
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 2 * ((r : ℝ) - 1) := by linarith
  have hhalf_le : (n : ℝ) / 2 ≤ (n : ℝ) - 2 * ((r : ℝ) - 1) := by linarith
  have hup_eps :
      (n : ℝ) * ((Finset.forkFreeEx n r : ℝ) / (n.choose (n / 2) : ℝ) - 1) <
        2 * ((r : ℝ) - 1) + ε := by
    have hmul := mul_le_mul_of_nonneg_left hdiv_up hn_pos.le
    have hdiff_eq :
        (n : ℝ) * (2 * ((r : ℝ) - 1) / ((n : ℝ) - 2 * ((r : ℝ) - 1))) - 2 * ((r : ℝ) - 1) =
          (4 * ((r : ℝ) - 1) ^ 2) / ((n : ℝ) - 2 * ((r : ℝ) - 1)) := by
      field_simp [hsub_pos.ne']
      ring
    have hquot_le :
        (4 * ((r : ℝ) - 1) ^ 2) / ((n : ℝ) - 2 * ((r : ℝ) - 1)) ≤
          8 * ((r : ℝ) - 1) ^ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ hsub_pos hn_pos]
      have hnonneg : 0 ≤ 4 * ((r : ℝ) - 1) ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_left hhalf_le hnonneg
      linarith [show 4 * ((r : ℝ) - 1) ^ 2 * ((n : ℝ) / 2) =
        2 * ((r : ℝ) - 1) ^ 2 * (n : ℝ) by ring,
        show (0 : ℝ) ≤ 6 * ((r : ℝ) - 1) ^ 2 * (n : ℝ) by positivity]
    have hNup_lt : 8 * ((r : ℝ) - 1) ^ 2 / ε < (n : ℝ) :=
      hN_up.trans_le (Nat.cast_le.mpr hn_Nup)
    have h8_lt : 8 * ((r : ℝ) - 1) ^ 2 / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn_pos]
      have hmul_eps := (div_lt_iff₀ hε).mp hNup_lt
      linarith
    linarith
  -- Lower bound from our construction (`\label{lem:free}`,
  -- `\label{lem:growth}`)
  let instNe : NeZero n := ⟨by omega⟩
  have hd_le : m.sum ≤ n :=
    ((le_max_left m.sum (r - 1)).trans (le_max_right 2 _)).trans (hN_ge.trans hn_N)
  have hr1_le : r - 1 ≤ n :=
    ((le_max_right m.sum (r - 1)).trans (le_max_right 2 _)).trans (hN_ge.trans hn_N)
  let X : Fin m.length → Finset (Fin n) := canonicalBlocks n m
  have hdisj : Pairwise (Disjoint on X) := pairwise_disjoint_canonicalBlocks n m
  have hcard : ∀ i : Fin m.length, #(X i) = m[i] := card_canonicalBlocks hd_le
  let ι : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  let C : Finset (ZMod n) := (univ.filter fun j : Fin n ↦ j.val < r - 1).image ι
  have hC : #C = r - 1 := by
    rw [card_image_of_injective _ ι.injective]
    have hmap : (univ.filter fun j : Fin n ↦ j.val < r - 1) = univ.map (Fin.castLEEmb hr1_le) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
    rw [hmap, card_map, card_fin]
  obtain ⟨a, ha⟩ := hprop hn_N X hdisj hcard ι hC
  have hfork_le : (#(forkFamily r X ι C a) : ℝ) ≤ (Finset.forkFreeEx n r : ℝ) :=
    Nat.cast_le.mpr (card_forkFamily_le_forkFreeEx hr X ι hC a)
  have hc_gt := hcoeff_gt (parityTau n)
  have hK_lt : K / (n : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hn_pos]
    have hNerr_lt : 2 * K / ε < (n : ℝ) := hN_err.trans_le (Nat.cast_le.mpr hn_Nerr)
    have hmul_eps := (div_lt_iff₀ hε).mp hNerr_lt
    linarith
  have hlow_eps :
      2 * ((r : ℝ) - 1) - ε <
        (n : ℝ) * ((Finset.forkFreeEx n r : ℝ) / (n.choose (n / 2) : ℝ) - 1) := by
    have hM_le : (n.choose (n / 2) : ℝ) *
        (1 + (forkTupleCoeff r (parityTau n) m - K / (n : ℝ)) / (n : ℝ)) ≤
        (Finset.forkFreeEx n r : ℝ) := ha.trans hfork_le
    have hdiv_low := (le_div_iff₀' hM_pos).mpr hM_le
    have hmul := mul_le_mul_of_nonneg_left hdiv_low hn_pos.le
    have halg : (n : ℝ) *
        (1 + (forkTupleCoeff r (parityTau n) m - K / (n : ℝ)) / (n : ℝ) - 1) =
        forkTupleCoeff r (parityTau n) m - K / (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Second-order asymptotic expansion of the extremal $r$-fork-free function: for every fixed
integer $r \ge 2$, $\mathrm{La}(n, V_r) = M_n (1 + \frac{2(r - 1)}{n} + o(n^{-1}))$ as
$n \to \infty$. -/
theorem forkFreeEx_asymptotic_second_order {r : ℕ} (hr : 2 ≤ r) :
    ∃ o : ℕ → ℝ,
      IsLittleO atTop o (fun n : ℕ ↦ ((n : ℝ))⁻¹) ∧
      ∀ᶠ n : ℕ in atTop,
        (Finset.forkFreeEx n r : ℝ) =
          (n.choose (n / 2) : ℝ) * (1 + 2 * ((r : ℝ) - 1) / (n : ℝ) + o n) := by
  let o : ℕ → ℝ := fun n ↦
    ((Finset.forkFreeEx n r : ℝ) / (n.choose (n / 2) : ℝ) - 1) - 2 * ((r : ℝ) - 1) / (n : ℝ)
  refine ⟨o, ?_, ?_⟩
  · rw [isLittleO_iff]
    intro c hc
    have htend := tendsto_mul_div_choose_sub_one_forkFreeEx hr
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend c hc
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hdist := (hN n hnN).le
    rw [Real.dist_eq] at hdist
    have ho_eq : o n =
        ((n : ℝ) * ((Finset.forkFreeEx n r : ℝ) / (n.choose (n / 2) : ℝ) - 1) -
          2 * ((r : ℝ) - 1)) * ((n : ℝ))⁻¹ := by
      dsimp [o]
      field_simp [hn_pos.ne']
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ho_eq, abs_mul, abs_inv, abs_of_pos hn_pos]
    exact mul_le_mul_of_nonneg_right hdist (inv_nonneg.mpr hn_pos.le)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hM_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
    dsimp [o]
    field_simp [hM_pos.ne']
    ring

/-- Little-$o$ difference formulation of the second-order asymptotic formula: for every fixed
integer $r \ge 2$, $\mathrm{La}(n, V_r) - M_n(1 + \frac{2(r - 1)}{n}) = o(M_n / n)$ as
$n \to \infty$. -/
theorem forkFreeEx_sub_main_isLittleO {r : ℕ} (hr : 2 ≤ r) :
    IsLittleO atTop
      (fun n : ℕ ↦
        (Finset.forkFreeEx n r : ℝ) -
          (n.choose (n / 2) : ℝ) * (1 + 2 * ((r : ℝ) - 1) / (n : ℝ)))
      (fun n : ℕ ↦ (n.choose (n / 2) : ℝ) / (n : ℝ)) := by
  obtain ⟨o, ho_little, ho_eq⟩ := forkFreeEx_asymptotic_second_order hr
  rw [isLittleO_iff] at ho_little ⊢
  intro c hc
  filter_upwards [ho_little hc, ho_eq, eventually_ge_atTop 1] with n hco heq hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hdiff :
      (Finset.forkFreeEx n r : ℝ) -
        (n.choose (n / 2) : ℝ) * (1 + 2 * ((r : ℝ) - 1) / (n : ℝ)) =
      (n.choose (n / 2) : ℝ) * o n := by
    rw [heq]
    ring
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hM_pos,
    abs_of_pos (div_pos hM_pos hn_pos)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hn_pos] at hco
  calc (n.choose (n / 2) : ℝ) * |o n|
      ≤ (n.choose (n / 2) : ℝ) * (c * ((n : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left hco hM_pos.le
    _ = c * ((n.choose (n / 2) : ℝ) / (n : ℝ)) := by ring

end MainTheorem

/-! ### Concrete intended-domain witness -/

section ConcreteWitness

/-- Concrete intended-domain witness on $\mathrm{Fin}\,8$: for $r = 2$, $\boldsymbol{m} = [4]$,
$X = \mathrm{canonicalBlocks}\,8\,[4]$, $\iota : \mathrm{Fin}\,8 \simeq \mathbb{Z}/8\mathbb{Z}$,
and $C = \{0\}$, there exists $a \in \mathbb{Z}/8\mathbb{Z}$ such that
$\mathcal{F}_a([4], X)$ is $2$-fork-free and strictly beats the Sperner threshold
$\binom{8}{4} = 70$. -/
theorem exists_forkFamily_beats_sperner_eight :
    let X := canonicalBlocks 8 [4]
    let ι : Fin 8 ≃ ZMod 8 := (ZMod.finEquiv 8).toEquiv
    ∃ a : ZMod 8,
      (forkFamily 2 X ι {0} a : Set (Finset (Fin 8))).IsForkFree 2 ∧
        Nat.choose 8 4 < #(forkFamily 2 X ι {0} a) := by
  dsimp only
  let X := canonicalBlocks 8 [4]
  let ι : Fin 8 ≃ ZMod 8 := (ZMod.finEquiv 8).toEquiv
  have hX0 : X 0 = ({0, 1, 2, 3} : Finset (Fin 8)) := by
    ext x
    fin_cases x <;>
      simp only [X, canonicalBlocks_def, mem_filter, mem_univ, true_and, mem_insert,
        mem_singleton] <;>
      decide
  have hX_eval : ∀ i : Fin 1, X i = ({0, 1, 2, 3} : Finset (Fin 8)) := by
    intro i
    fin_cases i
    exact hX0
  have hBU : blockUnion X = ({0, 1, 2, 3} : Finset (Fin 8)) := by
    rw [blockUnion_def]
    ext x
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ by rw [hX_eval i] at hi; exact hi,
      fun hx ↦ ⟨0, by rw [hX0]; exact hx⟩⟩
  have hd : #(blockUnion X) = 4 := by
    rw [hBU]
    decide
  obtain ⟨a, ha⟩ :=
    exists_card_forkFamily_ge_average (r := 2) (n := 8) (by omega) (by omega) hd ι
      (C := {0}) (by simp)
  refine ⟨a, isForkFree_forkFamily (by omega) X ι (by simp) a, ?_⟩
  let P₀ : Finset (Fin 8) := {0, 1, 2, 3}
  have htraceU : traceU 2 X = {P₀} := by
    ext P
    simp only [mem_traceU, mem_traceUi, mem_singleton]
    constructor
    · rintro ⟨i, hPsub, _, hle⟩
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      have hmiss0 : #(X 0 \ P) = 0 := by
        rw [← blockMissing_def]
        omega
      have hXsub : X 0 ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hmiss0)
      rw [hBU] at hPsub
      rw [hX0] at hXsub
      exact Subset.antisymm hPsub hXsub
    · rintro rfl
      refine ⟨0, hBU.symm.subset, fun j hj ↦ absurd hj (Nat.not_lt_zero _), ?_⟩
      rw [blockMissing_def, hX0]
      simp [P₀]
  have hcard_P₀ : #P₀ = 4 := by decide
  have hP₀_val : (traceUpperCount 8 4 P₀ : ℝ) - (traceLowerCount 8 4 P₀ : ℝ) = 3 := by
    have h1 : traceUpperCount 8 4 P₀ = 4 := by
      rw [traceUpperCount_def, middleHeight_def, hcard_P₀]
      norm_num
    have h2 : traceLowerCount 8 4 P₀ = 1 := by
      rw [traceLowerCount_def, middleHeight_sub_one, hcard_P₀]
      norm_num
    rw [h1, h2]
    norm_num
  have hV_nonneg :
      0 ≤ ((2 : ℝ) - 1) / (8 : ℝ) * ∑ P ∈ traceV 2 X, (traceUpperCount 8 4 P : ℝ) := by
    positivity
  have h8_div : (8 : ℕ) / 2 = 4 := rfl
  rw [h8_div, htraceU, sum_singleton, hP₀_val] at ha
  have hlt_real : (Nat.choose 8 4 : ℝ) < (#(forkFamily 2 X ι {0} a) : ℝ) := by linarith
  exact_mod_cast hlt_real

end ConcreteWitness

end Papers.arxiv_2609_30336
