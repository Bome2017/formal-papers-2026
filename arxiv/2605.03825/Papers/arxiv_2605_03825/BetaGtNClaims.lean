module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Yichen Wang, Mei Lu, "A
   generalization of Erdős-Hajnal problem on paths with equal-degree endpoints",
   arXiv:2605.03825, https://arxiv.org/abs/2605.03825. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03825.BetaGtNGammaY

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (`β > n`): Claims 3.5–3.7 (`B \ B'`, `D \ D'`, and Empty Subgraphs)

This module formalizes Claims 3.5–3.7 (`main.tex` L492–617) and re-exports `BetaGtNGammaY`,
`BetaGtNDegreeD`, `BetaGtNPathHelpers`, and `BetaGtNMissing` for downstream `BetaGtNConclusion`.

## Main declarations

* `Papers.arxiv_2605_03825.claim_B_sdiff_B'`: Claim 3.5 (`#(B \ B') ≤ 6 C n^{0.6}`).
* `Papers.arxiv_2605_03825.claim_D_sdiff_D'`: Claim 3.6 (`#(D \ D') ≤ C n^{0.6}`).
* `Papers.arxiv_2605_03825.claim_empty_sets`: Claim 3.7 (`N(t) ∩ B = ∅` for `t ∈ B'`, and
  `G[D']`, `G[D₁]`, and `G[D₁, B]` have no edges).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.03825`), Section 3:
* L492–535 (`claim: B setminus B'`): `claim_B_sdiff_B'`.
* L537–551 (`claim: D setminus D'`): `claim_D_sdiff_D'`.
* L564–617 (`claim: empty sets`, `fig: B' has neighbor in B`, `fig: G[D'] empty`,
  `fig: G[D_1] empty`, `fig: G[D_1,B] empty`): `claim_empty_sets`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_03825

open Finset
open SimpleGraph (IsEqualDegreePathFree isEqualDegreePathFree_def)

/-! ### 1. Claims 3.5 and 3.6: Sizes of `B \ B'` and `D \ D'` -/

section ClaimsSdiff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper factoring `r := (n : ℝ) ^ (1 / 20 : ℝ)` threshold bounds from `hℓ` and `hn`. -/
private theorem threshold_rpow_facts {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n) :
    let r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
    500 * (ℓ : ℝ) ≤ r ∧ (3 : ℝ) ≤ (ℓ : ℝ) ∧ 1500 ≤ r ∧ (n : ℝ) = r ^ 20 ∧
      Real.sqrt (n : ℝ) = r ^ 10 ∧ (n : ℝ) ^ ((12 : ℝ) / 20) = r ^ 12 := by
  intro r
  have hr : 500 * (ℓ : ℝ) ≤ r := by
    have hpow : (500 * ℓ) ^ 20 ≤ n := by simpa [thresholdPoly_eq] using hn
    simpa [r] using nat_le_rpow_inv_twenty hpow
  have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hr1500 : (1500 : ℝ) ≤ r := by linarith
  have hn_eq : (n : ℝ) = r ^ 20 := by
    rw [show (n : ℝ) = (n : ℝ) ^ (((20 : ℕ) : ℝ) / 20) by norm_num, rpow_div_twenty_eq 20]
  have hsqrt_eq : Real.sqrt (n : ℝ) = r ^ 10 := by
    rw [sqrt_eq_rpow_ten_div_twenty, show (10 : ℝ) / 20 = ((10 : ℕ) : ℝ) / 20 by norm_num,
      rpow_div_twenty_eq]
  have hr12_eq : (n : ℝ) ^ ((12 : ℝ) / 20) = r ^ 12 := by
    rw [show (12 : ℝ) / 20 = ((12 : ℕ) : ℝ) / 20 by norm_num, rpow_div_twenty_eq]
  exact ⟨hr, hℓr, hr1500, hn_eq, hsqrt_eq, hr12_eq⟩

/-- Claim 3.5 (`claim: B setminus B'`, L501–535): `#(B \ B') ≤ 6 C n^{0.6}`
where `C = betaGtNConst ℓ = 300 * ℓ`. -/
theorem claim_B_sdiff_B' {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    (#(B G u₁ u₂ \ B' G u₁ u₂ ℓ) : ℝ) ≤
      6 * betaGtNConst ℓ * (n : ℝ) ^ ((12 : ℝ) / 20) := by
  classical
  by_contra hbig
  push Not at hbig
  obtain ⟨_, _, _, _, hB12_eq, _, _⟩ := eq_using_c hV hu_ne hdeg hβ
  obtain ⟨hγ_le, ⟨v₁, hv₁, v₂, hv₂, hv12, hd₁, hd₂⟩, _⟩ :=
    exists_two_eq_maxDupDegD hV hE hℓ hn hu_ne hdeg hβ hfree
  obtain ⟨hc_ub, _, hγ_lb⟩ := claim_lower_bound_gamma_y hV hE hℓ hn hu_ne hdeg hβ hfree
    hv₁ hv₂ hv12 hd₁ hd₂
  have hd_lb := claim_lower_bound_D hV hE hℓ hn hu_ne hdeg hβ hfree
  have hB := eq_missing_B_tight hV (by omega) hu_ne hdeg hβ hfree
  have hY := (eq_missing_Y hV hℓ hu_ne hdeg hβ hfree hv₁ hv₂ hv12 hd₁ hd₂).1
  have hMle : (#Gᶜ.edgeFinset : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast card_compl_edgeFinset_le_sq hV hE
  set c : ℕ := G.degree u₁ - n - adjInd G u₁ u₂
  set γ : ℕ := maxDupDegD G u₁ u₂
  set C : ℝ := betaGtNConst ℓ
  set r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  obtain ⟨hr, hℓr, hr1500, hn_eq, hsqrt_eq, hr12_eq⟩ := threshold_rpow_facts hℓ hn
  have hr : 500 * (ℓ : ℝ) ≤ r := hr
  have hr1500 : (1500 : ℝ) ≤ r := hr1500
  have hn_eq : (n : ℝ) = r ^ 20 := hn_eq
  have hsqrt_eq : Real.sqrt (n : ℝ) = r ^ 10 := hsqrt_eq
  have hr12_eq : (n : ℝ) ^ ((12 : ℝ) / 20) = r ^ 12 := hr12_eq
  have hd_r : r ^ 18 < (#(D G u₁ u₂) : ℝ) := by
    rw [show (18 : ℝ) / 20 = ((18 : ℕ) : ℝ) / 20 by norm_num, rpow_div_twenty_eq 18] at hd_lb
    exact hd_lb
  have hC_eq : C = 300 * (ℓ : ℝ) := betaGtNConst_eq ℓ
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  -- M[B, D] ≥ M[B \ B', D] ≥ #(B \ B') * (d / 2 - 2 ℓ) ≥ 6 C r^12 * (r^18 / 3) = 2 C r^30
  have hB_sdiff_D : (#(B G u₁ u₂ \ B' G u₁ u₂ ℓ) : ℝ) *
      ((#(D G u₁ u₂) : ℝ) / 2 - 2 * (ℓ : ℝ)) ≤
      (#(missingBetween G (B G u₁ u₂) (D G u₁ u₂)) : ℝ) := by
    have hdisj : Disjoint (B G u₁ u₂ \ B' G u₁ u₂ ℓ) (D G u₁ u₂) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset (B_disjoint_D G u₁ u₂)
    have hsub : missingBetween G (B G u₁ u₂ \ B' G u₁ u₂ ℓ) (D G u₁ u₂) ⊆
        missingBetween G (B G u₁ u₂) (D G u₁ u₂) :=
      missingBetween_subset_missingBetween G Finset.sdiff_subset (Subset.refl _)
    have hsum := card_missingBetween_eq_sum G hdisj
    have hnat : #(B G u₁ u₂ \ B' G u₁ u₂ ℓ) * (#(D G u₁ u₂) - 4 * ℓ) ≤
        2 * #(missingBetween G (B G u₁ u₂ \ B' G u₁ u₂ ℓ) (D G u₁ u₂)) := by
      rw [hsum, Finset.mul_sum]
      calc #(B G u₁ u₂ \ B' G u₁ u₂ ℓ) * (#(D G u₁ u₂) - 4 * ℓ)
          = ∑ _ ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, (#(D G u₁ u₂) - 4 * ℓ) := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ B G u₁ u₂ \ B' G u₁ u₂ ℓ, 2 * (#(D G u₁ u₂) - degOn G (D G u₁ u₂) w) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hw1 := Finset.mem_sdiff.mp hw
            have hlt : 2 * degOn G (D G u₁ u₂) w < #(D G u₁ u₂) + 4 * ℓ := by
              by_contra hge
              exact hw1.2 (mem_B'_iff.mpr ⟨hw1.1, by omega⟩)
            have hleD := degOn_le_card G (D G u₁ u₂) w
            omega
    have hcast : ((#(B G u₁ u₂ \ B' G u₁ u₂ ℓ) * (#(D G u₁ u₂) - 4 * ℓ) : ℕ) : ℝ) ≤
        2 * (#(missingBetween G (B G u₁ u₂) (D G u₁ u₂)) : ℝ) := by
      exact_mod_cast le_trans hnat (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
    have h4l_d : 4 * ℓ ≤ #(D G u₁ u₂) := by
      have h1 : (4 * ℓ : ℝ) ≤ r ^ 18 := by
        have h2 : (1 : ℝ) ≤ r ^ 17 := one_le_pow₀ (by linarith only [hr1500])
        have h4r : (4 * ℓ : ℝ) ≤ r := by linarith only [hr]
        calc (4 * ℓ : ℝ) ≤ r := h4r
          _ = r * 1 := by ring
          _ ≤ r * r ^ 17 := mul_le_mul_of_nonneg_left h2 (by linarith only [hr1500])
          _ = r ^ 18 := by ring
      have hlt_n : (4 * ℓ : ℝ) < (#(D G u₁ u₂) : ℝ) := lt_of_le_of_lt h1 hd_r
      exact le_of_lt (by exact_mod_cast hlt_n)
    rw [Nat.cast_mul, Nat.cast_sub h4l_d] at hcast
    push_cast at hcast
    linarith only [hcast]
  have hd_half : (49 : ℝ) / 100 * r ^ 18 ≤ (#(D G u₁ u₂) : ℝ) / 2 - 2 * (ℓ : ℝ) := by
    have h1 : 2 * (ℓ : ℝ) ≤ (1 : ℝ) / 100 * r ^ 18 := by
      have h100 : 200 * (ℓ : ℝ) ≤ r := by linarith only [hr]
      have hr1 : (1 : ℝ) ≤ r ^ 17 := one_le_pow₀ (by linarith only [hr1500])
      have h200 : 200 * (ℓ : ℝ) ≤ r * r ^ 17 := by
        calc 200 * (ℓ : ℝ) ≤ r := h100
          _ = r * 1 := by ring
          _ ≤ r * r ^ 17 := mul_le_mul_of_nonneg_left hr1 (by linarith only [hr1500])
      rw [show r * r ^ 17 = r ^ 18 by ring] at h200
      linarith only [h200]
    linarith only [hd_r, h1]
  have hMBD_big : (294 : ℝ) / 100 * C * r ^ 30 ≤
      (#(missingBetween G (B G u₁ u₂) (D G u₁ u₂)) : ℝ) := by
    rw [hr12_eq] at hbig
    have hnn2 : 0 ≤ (49 : ℝ) / 100 * r ^ 18 := by positivity
    calc (294 : ℝ) / 100 * C * r ^ 30 = (6 * C * r ^ 12) * ((49 : ℝ) / 100 * r ^ 18) := by ring
      _ ≤ (#(B G u₁ u₂ \ B' G u₁ u₂ ℓ) : ℝ) * ((#(D G u₁ u₂) : ℝ) / 2 - 2 * (ℓ : ℝ)) :=
          mul_le_mul (le_of_lt hbig) hd_half hnn2 (Nat.cast_nonneg _)
      _ ≤ (#(missingBetween G (B G u₁ u₂) (D G u₁ u₂)) : ℝ) := hB_sdiff_D
  have hRHS_ub : (((#(B12 G u₁ u₂) + 1).choose 2 : ℕ) : ℝ) - ((γ.choose 2 : ℕ) : ℝ) -
      2 * (n : ℝ) * (c : ℝ) - 2 * (n : ℝ) ≤ (201 : ℝ) / 100 * C * r ^ 30 := by
    have hb12_le : #(B12 G u₁ u₂) ≤ n + c := by
      have := (eq_using_c hV hu_ne hdeg hβ).2.1; omega
    have halg := eq_missing_B12_D_alg (n := n) hB12_eq hb12_le hγ_le
    have hd_γ_nn : 0 ≤ (#(D G u₁ u₂) : ℝ) - (γ : ℝ) := by
      have : (γ : ℝ) ≤ (#(D G u₁ u₂) : ℝ) := by exact_mod_cast hγ_le
      linarith only [this]
    have htri_nn :
        0 ≤ ((#(D G u₁ u₂) : ℝ) - (γ : ℝ)) * ((#(D G u₁ u₂) : ℝ) - (γ : ℝ) + 1) / 2 := by
      nlinarith only [hd_γ_nn]
    have hb12_ub : (#(B12 G u₁ u₂) : ℝ) ≤ (n : ℝ) + (c : ℝ) := by exact_mod_cast hb12_le
    rw [hsqrt_eq] at hc_ub hγ_lb
    have hc_small : (c : ℝ) ≤ (1 : ℝ) / 200 * (n : ℝ) := by
      have hr0 : (0 : ℝ) ≤ r := by linarith only [hr1500]
      have hC_r : 200 * C ≤ r ^ 10 := by
        have hr2 : 200 * C ≤ r ^ 2 := by
          have hCr : 200 * C ≤ r * 120 := by rw [hC_eq]; linarith only [hr]
          have h120 : (120 : ℝ) ≤ r := by linarith only [hr1500]
          have hmul := mul_le_mul_of_nonneg_left h120 hr0
          linarith only [hCr, hmul, show r * r = r ^ 2 from (sq r).symm]
        have h2 : (1 : ℝ) ≤ r ^ 8 := one_le_pow₀ (by linarith only [hr1500])
        rw [show (10 : ℕ) = 2 + 8 by decide, pow_add]
        exact le_trans hr2 (by
          calc r ^ 2 = r ^ 2 * 1 := by ring
            _ ≤ r ^ 2 * r ^ 8 := mul_le_mul_of_nonneg_left h2 (by positivity))
      have hmul : C * r ^ 10 ≤ (1 : ℝ) / 200 * r ^ 20 := by
        rw [show (20 : ℕ) = 10 + 10 by decide, pow_add]
        have := mul_le_mul_of_nonneg_right hC_r (pow_nonneg hr0 10)
        linarith only [this]
      rw [hn_eq]; linarith only [hc_ub, hmul]
    have hprod_ub : (#(B12 G u₁ u₂) : ℝ) * ((#(D G u₁ u₂) : ℝ) - (γ : ℝ)) ≤
        ((201 : ℝ) / 200 * (n : ℝ)) * (2 * C * r ^ 10) :=
      mul_le_mul (by linarith only [hb12_ub, hc_small])
        (by linarith only [hγ_lb]) hd_γ_nn (by positivity)
    have hprod_eq : ((201 : ℝ) / 200 * (n : ℝ)) * (2 * C * r ^ 10) =
        (201 : ℝ) / 100 * C * r ^ 30 := by rw [hn_eq]; ring
    linarith only [halg, htri_nn, hprod_ub, hprod_eq]
  set M_B := missingOn G (B G u₁ u₂ ∪ {u₁, u₂})
  set M_BD_all := missingBetween G (B G u₁ u₂) (D G u₁ u₂)
  set M_Y := missingOn G (Y G u₁ u₂ v₁ v₂)
  have hY_D : Y G u₁ u₂ v₁ v₂ ⊆ D G u₁ u₂ := (Y_card_eq hd₁ hd₂).2.2.2.2.2.2
  have hd_B_BD : Disjoint M_B M_BD_all :=
    disjoint_missingOn_missingBetween (Or.inr (B_pair_disjoint_D G u₁ u₂))
  have hd_B_Y : Disjoint M_B M_Y := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ a b =>
      exact Finset.disjoint_left.mp (B_pair_disjoint_D G u₁ u₂)
        ((mem_missingOn_iff.mp he1).2 a (Sym2.mem_mk_left a b))
        (hY_D ((mem_missingOn_iff.mp he2).2 a (Sym2.mem_mk_left a b)))
  have hd_BD_Y : Disjoint M_BD_all M_Y := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_missingBetween_iff.mp he1 with ⟨_, b, hbB, d, hdD, rfl⟩
    exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) hbB
      (hY_D ((mem_missingOn_iff.mp he2).2 b (Sym2.mem_mk_left b d)))
  have hsub_all : M_B ∪ M_BD_all ∪ M_Y ⊆ Gᶜ.edgeFinset :=
    Finset.union_subset (Finset.union_subset
      (missingOn_subset_compl_edgeFinset G _)
      (missingBetween_subset_compl_edgeFinset G _ _))
      (missingOn_subset_compl_edgeFinset G _)
  have hcard_all : #M_B + #M_BD_all + #M_Y ≤ #Gᶜ.edgeFinset := by
    have hle := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_B_Y, hd_BD_Y⟩),
      Finset.card_union_of_disjoint hd_B_BD] at hle
    exact hle
  have hcard_r : (#M_B : ℝ) + (#M_BD_all : ℝ) + (#M_Y : ℝ) ≤ (#Gᶜ.edgeFinset : ℝ) := by
    exact_mod_cast hcard_all
  have hB' : (c : ℝ) ^ 2 + 2 * (n : ℝ) * (c : ℝ) + (n : ℝ) ^ 2 -
      (((#(B12 G u₁ u₂) + 1).choose 2 : ℕ) : ℝ) - 8 * (ℓ : ℝ) * (n : ℝ) ≤ (#M_B : ℝ) := by
    have hcn' : ((c + n : ℕ) : ℝ) = (c : ℝ) + (n : ℝ) := by push_cast; rfl
    dsimp only at hB
    rw [hcn'] at hB
    linarith only [hB, show ((c : ℝ) + (n : ℝ)) ^ 2 =
      (c : ℝ) ^ 2 + 2 * (n : ℝ) * (c : ℝ) + (n : ℝ) ^ 2 by ring]
  have h16ln_lt : 16 * (ℓ : ℝ) * (n : ℝ) + 2 * (n : ℝ) < (93 : ℝ) / 100 * C * r ^ 30 := by
    have h10 : (1 : ℝ) ≤ r ^ 10 := one_le_pow₀ (by linarith only [hr1500])
    have hpow : r ^ 20 ≤ r ^ 30 := by
      rw [show (30 : ℕ) = 20 + 10 by decide, pow_add]
      calc r ^ 20 = r ^ 20 * 1 := by ring
        _ ≤ r ^ 20 * r ^ 10 := mul_le_mul_of_nonneg_left h10 (by positivity)
    have h1 : 16 * (ℓ : ℝ) * (n : ℝ) + 2 * (n : ℝ) ≤ (16 * (ℓ : ℝ) + 2) * r ^ 30 := by
      rw [hn_eq]
      have hfac : 16 * (ℓ : ℝ) * r ^ 20 + 2 * r ^ 20 = (16 * (ℓ : ℝ) + 2) * r ^ 20 := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have h2 : 16 * (ℓ : ℝ) + 2 < (93 : ℝ) / 100 * C := by rw [hC_eq]; linarith only [hℓr]
    have hr30_pos : (0 : ℝ) < r ^ 30 := pow_pos (by linarith only [hr1500]) 30
    have h3 : (16 * (ℓ : ℝ) + 2) * r ^ 30 < (93 : ℝ) / 100 * C * r ^ 30 :=
      mul_lt_mul_of_pos_right h2 hr30_pos
    linarith only [h1, h3]
  have hc0 : (0 : ℝ) ≤ (c : ℝ) ^ 2 := sq_nonneg _
  have hnc0 : (0 : ℝ) ≤ 2 * (n : ℝ) * (c : ℝ) := by positivity
  have hY' : ((γ.choose 2 : ℕ) : ℝ) - 8 * (ℓ : ℝ) * (n : ℝ) ≤ (#M_Y : ℝ) := hY
  have hMBD_mono : (#(missingBetween G (B G u₁ u₂) (D G u₁ u₂)) : ℝ) = (#M_BD_all : ℝ) := rfl
  have hbad : (n : ℝ) ^ 2 + (93 : ℝ) / 100 * C * r ^ 30 - 16 * (ℓ : ℝ) * (n : ℝ) - 2 * (n : ℝ) ≤
      (#Gᶜ.edgeFinset : ℝ) := by
    linarith only [hB', hY', hRHS_ub, hMBD_big, hMBD_mono, hcard_r, hc0, hnc0]
  linarith only [hMle, hbad, h16ln_lt]

/-- Claim 3.6 (`claim: D setminus D'`, L543–551): `#(D \ D') ≤ C n^{0.6}`
where `C = betaGtNConst ℓ = 300 * ℓ`. -/
theorem claim_D_sdiff_D' {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    (#(D G u₁ u₂ \ D' G u₁ u₂ ℓ) : ℝ) ≤
      betaGtNConst ℓ * (n : ℝ) ^ ((12 : ℝ) / 20) := by
  classical
  by_contra hbig
  push Not at hbig
  obtain ⟨hb12, _, _, hBD, hB12_eq, _, hβeq⟩ := eq_using_c hV hu_ne hdeg hβ
  obtain ⟨hγ_le, ⟨v₁, hv₁, v₂, hv₂, hv12, hd₁, hd₂⟩, _⟩ :=
    exists_two_eq_maxDupDegD hV hE hℓ hn hu_ne hdeg hβ hfree
  obtain ⟨hc_ub, _, hγ_lb⟩ := claim_lower_bound_gamma_y hV hE hℓ hn hu_ne hdeg hβ hfree
    hv₁ hv₂ hv12 hd₁ hd₂
  have hB := eq_missing_B_tight hV (by omega) hu_ne hdeg hβ hfree
  have hY := (eq_missing_Y hV hℓ hu_ne hdeg hβ hfree hv₁ hv₂ hv12 hd₁ hd₂).1
  have hMle : (#Gᶜ.edgeFinset : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast card_compl_edgeFinset_le_sq hV hE
  set c : ℕ := G.degree u₁ - n - adjInd G u₁ u₂
  set γ : ℕ := maxDupDegD G u₁ u₂
  set C : ℝ := betaGtNConst ℓ
  set r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  obtain ⟨hr, hℓr, hr1500, hn_eq, hsqrt_eq, hr12_eq⟩ := threshold_rpow_facts hℓ hn
  have hr : 500 * (ℓ : ℝ) ≤ r := hr
  have hr1500 : (1500 : ℝ) ≤ r := hr1500
  have hn_eq : (n : ℝ) = r ^ 20 := hn_eq
  have hsqrt_eq : Real.sqrt (n : ℝ) = r ^ 10 := hsqrt_eq
  have hr12_eq : (n : ℝ) ^ ((12 : ℝ) / 20) = r ^ 12 := hr12_eq
  have hC_eq : C = 300 * (ℓ : ℝ) := betaGtNConst_eq ℓ
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  -- Each w ∈ D \ D' contributes ≥ b/2 - 2ℓ ≥ n/3 missing edges in G[D, B] = G[B, D]
  have hD_sdiff_B : (#(D G u₁ u₂ \ D' G u₁ u₂ ℓ) : ℝ) *
      ((#(B G u₁ u₂) : ℝ) / 2 - 2 * (ℓ : ℝ)) ≤
      (#(missingBetween G (B G u₁ u₂) (D G u₁ u₂)) : ℝ) := by
    have hdisj : Disjoint (D G u₁ u₂ \ D' G u₁ u₂ ℓ) (B G u₁ u₂) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset (B_disjoint_D G u₁ u₂).symm
    have hsub : missingBetween G (D G u₁ u₂ \ D' G u₁ u₂ ℓ) (B G u₁ u₂) ⊆
        missingBetween G (B G u₁ u₂) (D G u₁ u₂) := by
      rw [missingBetween_comm G (B G u₁ u₂) (D G u₁ u₂)]
      exact missingBetween_subset_missingBetween G Finset.sdiff_subset (Subset.refl _)
    have hsum := card_missingBetween_eq_sum G hdisj
    have hnat : #(D G u₁ u₂ \ D' G u₁ u₂ ℓ) * (#(B G u₁ u₂) - 4 * ℓ) ≤
        2 * #(missingBetween G (D G u₁ u₂ \ D' G u₁ u₂ ℓ) (B G u₁ u₂)) := by
      rw [hsum, Finset.mul_sum]
      calc #(D G u₁ u₂ \ D' G u₁ u₂ ℓ) * (#(B G u₁ u₂) - 4 * ℓ)
          = ∑ _ ∈ D G u₁ u₂ \ D' G u₁ u₂ ℓ, (#(B G u₁ u₂) - 4 * ℓ) := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ D G u₁ u₂ \ D' G u₁ u₂ ℓ, 2 * (#(B G u₁ u₂) - degOn G (B G u₁ u₂) w) := by
            refine Finset.sum_le_sum fun w hw ↦ ?_
            have hw1 := Finset.mem_sdiff.mp hw
            have hlt : 2 * degOn G (B G u₁ u₂) w < #(B G u₁ u₂) + 4 * ℓ := by
              by_contra hge
              exact hw1.2 (mem_D'_iff.mpr ⟨hw1.1, by omega⟩)
            have hleB := degOn_le_card G (B G u₁ u₂) w
            omega
    have hcast : ((#(D G u₁ u₂ \ D' G u₁ u₂ ℓ) * (#(B G u₁ u₂) - 4 * ℓ) : ℕ) : ℝ) ≤
        2 * (#(missingBetween G (B G u₁ u₂) (D G u₁ u₂)) : ℝ) := by
      exact_mod_cast le_trans hnat (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub))
    have hb_ge_n : n ≤ #(B G u₁ u₂) := by
      have := (eq_using_c hV hu_ne hdeg hβ).2.1
      have := (eq_using_c hV hu_ne hdeg hβ).2.2.1
      omega
    have h4l_b : 4 * ℓ ≤ #(B G u₁ u₂) := by
      have h1 : (4 * ℓ : ℝ) ≤ (n : ℝ) := by
        rw [hn_eq]
        have hr1 : (1 : ℝ) ≤ r ^ 19 := one_le_pow₀ (by linarith only [hr1500])
        calc (4 * ℓ : ℝ) ≤ r := by linarith only [hr]
          _ = r * 1 := by ring
          _ ≤ r * r ^ 19 := mul_le_mul_of_nonneg_left hr1 (by linarith only [hr1500])
          _ = r ^ 20 := by ring
      have h2 : 4 * ℓ ≤ n := by exact_mod_cast h1
      omega
    rw [Nat.cast_mul, Nat.cast_sub h4l_b] at hcast
    push_cast at hcast
    linarith only [hcast]
  have hb_third : (n : ℝ) / 3 ≤ (#(B G u₁ u₂) : ℝ) / 2 - 2 * (ℓ : ℝ) := by
    have hb_ge_n : (n : ℝ) ≤ (#(B G u₁ u₂) : ℝ) := by
      have := (eq_using_c hV hu_ne hdeg hβ).2.1
      have := (eq_using_c hV hu_ne hdeg hβ).2.2.1
      exact_mod_cast (by omega : n ≤ #(B G u₁ u₂))
    have h2l_n : 2 * (ℓ : ℝ) ≤ (n : ℝ) / 6 := by
      rw [hn_eq]
      have h12 : 12 * (ℓ : ℝ) ≤ r := by linarith only [hr]
      have hr1 : (1 : ℝ) ≤ r ^ 19 := one_le_pow₀ (by linarith only [hr1500])
      have hle : r ≤ r ^ 20 := by
        calc r = r * 1 := by ring
          _ ≤ r * r ^ 19 := mul_le_mul_of_nonneg_left hr1 (by linarith only [hr1500])
          _ = r ^ 20 := by ring
      linarith only [h12, hle]
    linarith only [hb_ge_n, h2l_n]
  have hMBD_big : C * r ^ 32 / 3 ≤ (#(missingBetween G (B G u₁ u₂) (D G u₁ u₂)) : ℝ) := by
    rw [hr12_eq] at hbig
    have hnn2 : 0 ≤ (n : ℝ) / 3 := by positivity
    calc C * r ^ 32 / 3 = (C * r ^ 12) * ((n : ℝ) / 3) := by rw [hn_eq]; ring
      _ ≤ (#(D G u₁ u₂ \ D' G u₁ u₂ ℓ) : ℝ) * ((#(B G u₁ u₂) : ℝ) / 2 - 2 * (ℓ : ℝ)) :=
          mul_le_mul (le_of_lt hbig) hb_third hnn2 (Nat.cast_nonneg _)
      _ ≤ (#(missingBetween G (B G u₁ u₂) (D G u₁ u₂)) : ℝ) := hD_sdiff_B
  have hRHS_ub : (((#(B12 G u₁ u₂) + 1).choose 2 : ℕ) : ℝ) - ((γ.choose 2 : ℕ) : ℝ) -
      2 * (n : ℝ) * (c : ℝ) - 2 * (n : ℝ) ≤ 3 * C * r ^ 30 := by
    have hb12_le : #(B12 G u₁ u₂) ≤ n + c := by
      have := (eq_using_c hV hu_ne hdeg hβ).2.1; omega
    have halg := eq_missing_B12_D_alg (n := n) hB12_eq hb12_le hγ_le
    have hd_γ_nn : 0 ≤ (#(D G u₁ u₂) : ℝ) - (γ : ℝ) := by
      have : (γ : ℝ) ≤ (#(D G u₁ u₂) : ℝ) := by exact_mod_cast hγ_le
      linarith only [this]
    have htri_nn :
        0 ≤ ((#(D G u₁ u₂) : ℝ) - (γ : ℝ)) * ((#(D G u₁ u₂) : ℝ) - (γ : ℝ) + 1) / 2 := by
      nlinarith only [hd_γ_nn]
    have hb12_ub : (#(B12 G u₁ u₂) : ℝ) ≤ (n : ℝ) + (c : ℝ) := by exact_mod_cast hb12_le
    rw [hsqrt_eq] at hc_ub hγ_lb
    have hc_small : (c : ℝ) ≤ (n : ℝ) / 2 := by
      have hr0 : (0 : ℝ) ≤ r := by linarith only [hr1500]
      have hC_r : 2 * C ≤ r ^ 10 := by
        have h1 : 2 * C ≤ 2 * r := by
          have hrC : 500 / 300 * C ≤ r := by rw [hC_eq]; linarith only [hr]
          linarith only [hrC, hC_pos]
        have h2 : (2 : ℝ) ≤ r := by linarith only [hr1500]
        have h3 : 2 * r ≤ r ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right h2 hr0
        have h8 : (1 : ℝ) ≤ r ^ 8 := one_le_pow₀ (by linarith only [hr1500])
        rw [show (10 : ℕ) = 2 + 8 by decide, pow_add]
        calc 2 * C ≤ 2 * r := h1
          _ ≤ r ^ 2 := h3
          _ = r ^ 2 * 1 := by ring
          _ ≤ r ^ 2 * r ^ 8 := mul_le_mul_of_nonneg_left h8 (by positivity)
      have hmul : C * r ^ 10 ≤ r ^ 20 / 2 := by
        rw [show (20 : ℕ) = 10 + 10 by decide, pow_add]
        have := mul_le_mul_of_nonneg_right hC_r (pow_nonneg hr0 10)
        linarith only [this]
      rw [hn_eq]; linarith only [hc_ub, hmul]
    have hprod_ub : (#(B12 G u₁ u₂) : ℝ) * ((#(D G u₁ u₂) : ℝ) - (γ : ℝ)) ≤
        (3 / 2 * (n : ℝ)) * (2 * C * r ^ 10) :=
      mul_le_mul (by linarith only [hb12_ub, hc_small])
        (by linarith only [hγ_lb]) hd_γ_nn (by positivity)
    have hprod_eq : (3 / 2 * (n : ℝ)) * (2 * C * r ^ 10) = 3 * C * r ^ 30 := by
      rw [hn_eq]; ring
    linarith only [halg, htri_nn, hprod_ub, hprod_eq]
  set M_B := missingOn G (B G u₁ u₂ ∪ {u₁, u₂})
  set M_BD_all := missingBetween G (B G u₁ u₂) (D G u₁ u₂)
  set M_Y := missingOn G (Y G u₁ u₂ v₁ v₂)
  have hY_D : Y G u₁ u₂ v₁ v₂ ⊆ D G u₁ u₂ := (Y_card_eq hd₁ hd₂).2.2.2.2.2.2
  have hd_B_BD : Disjoint M_B M_BD_all :=
    disjoint_missingOn_missingBetween (Or.inr (B_pair_disjoint_D G u₁ u₂))
  have hd_B_Y : Disjoint M_B M_Y := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ a b =>
      exact Finset.disjoint_left.mp (B_pair_disjoint_D G u₁ u₂)
        ((mem_missingOn_iff.mp he1).2 a (Sym2.mem_mk_left a b))
        (hY_D ((mem_missingOn_iff.mp he2).2 a (Sym2.mem_mk_left a b)))
  have hd_BD_Y : Disjoint M_BD_all M_Y := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases mem_missingBetween_iff.mp he1 with ⟨_, b, hbB, d, hdD, rfl⟩
    exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) hbB
      (hY_D ((mem_missingOn_iff.mp he2).2 b (Sym2.mem_mk_left b d)))
  have hsub_all : M_B ∪ M_BD_all ∪ M_Y ⊆ Gᶜ.edgeFinset :=
    Finset.union_subset (Finset.union_subset
      (missingOn_subset_compl_edgeFinset G _)
      (missingBetween_subset_compl_edgeFinset G _ _))
      (missingOn_subset_compl_edgeFinset G _)
  have hcard_all : #M_B + #M_BD_all + #M_Y ≤ #Gᶜ.edgeFinset := by
    have hle := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_B_Y, hd_BD_Y⟩),
      Finset.card_union_of_disjoint hd_B_BD] at hle
    exact hle
  have hcard_r : (#M_B : ℝ) + (#M_BD_all : ℝ) + (#M_Y : ℝ) ≤ (#Gᶜ.edgeFinset : ℝ) := by
    exact_mod_cast hcard_all
  have hB' : (c : ℝ) ^ 2 + 2 * (n : ℝ) * (c : ℝ) + (n : ℝ) ^ 2 -
      (((#(B12 G u₁ u₂) + 1).choose 2 : ℕ) : ℝ) - 8 * (ℓ : ℝ) * (n : ℝ) ≤ (#M_B : ℝ) := by
    have hcn' : ((c + n : ℕ) : ℝ) = (c : ℝ) + (n : ℝ) := by push_cast; rfl
    dsimp only at hB
    rw [hcn'] at hB
    linarith only [hB, show ((c : ℝ) + (n : ℝ)) ^ 2 =
      (c : ℝ) ^ 2 + 2 * (n : ℝ) * (c : ℝ) + (n : ℝ) ^ 2 by ring]
  have h32_big : 3 * C * r ^ 30 + 16 * (ℓ : ℝ) * (n : ℝ) + 2 * (n : ℝ) < C * r ^ 32 / 3 := by
    have hr0 : (0 : ℝ) ≤ r := by linarith only [hr1500]
    have hr2_big : (1500 : ℝ) * 1500 ≤ r ^ 2 := by
      have hm := mul_le_mul hr1500 hr1500 (by norm_num) hr0
      simpa [sq] using hm
    have hr30_nn : 0 ≤ r ^ 30 := pow_nonneg hr0 30
    have hr30_pos : 0 < r ^ 30 := pow_pos (by linarith only [hr1500]) 30
    have h1 : 3 * C * r ^ 30 + (16 * (ℓ : ℝ) + 2) * r ^ 20 ≤ 4 * C * r ^ 30 := by
      have h10 : (1 : ℝ) ≤ r ^ 10 := one_le_pow₀ (by linarith only [hr1500])
      have hpow : r ^ 20 ≤ r ^ 30 := by
        rw [show (30 : ℕ) = 20 + 10 by decide, pow_add]
        calc r ^ 20 = r ^ 20 * 1 := by ring
          _ ≤ r ^ 20 * r ^ 10 := mul_le_mul_of_nonneg_left h10 (by positivity)
      have h16a : (16 * (ℓ : ℝ) + 2) * r ^ 20 ≤ (16 * (ℓ : ℝ) + 2) * r ^ 30 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      have h16b : 16 * (ℓ : ℝ) + 2 ≤ C := by rw [hC_eq]; linarith only [hℓr]
      have h16c : (16 * (ℓ : ℝ) + 2) * r ^ 30 ≤ C * r ^ 30 :=
        mul_le_mul_of_nonneg_right h16b hr30_nn
      linarith only [h16a, h16c]
    have h2 : 4 * C * r ^ 30 < C * r ^ 32 / 3 := by
      rw [show (32 : ℕ) = 30 + 2 by decide, pow_add]
      have hC30_nn : 0 ≤ C * r ^ 30 := mul_nonneg hC_pos.le hr30_nn
      have hmul : (1500 : ℝ) * 1500 * (C * r ^ 30) ≤ r ^ 2 * (C * r ^ 30) :=
        mul_le_mul_of_nonneg_right hr2_big hC30_nn
      have hpos : (0 : ℝ) < C * r ^ 30 := mul_pos hC_pos hr30_pos
      linarith only [hmul, hpos, show C * (r ^ 30 * r ^ 2) = r ^ 2 * (C * r ^ 30) by ring]
    rw [hn_eq]; linarith only [h1, h2]
  have hc0 : (0 : ℝ) ≤ (c : ℝ) ^ 2 := sq_nonneg _
  have hnc0 : (0 : ℝ) ≤ 2 * (n : ℝ) * (c : ℝ) := by positivity
  have hY' : ((γ.choose 2 : ℕ) : ℝ) - 8 * (ℓ : ℝ) * (n : ℝ) ≤ (#M_Y : ℝ) := hY
  have hMBD_mono : (#(missingBetween G (B G u₁ u₂) (D G u₁ u₂)) : ℝ) = (#M_BD_all : ℝ) := rfl
  have hbad : (n : ℝ) ^ 2 + C * r ^ 32 / 3 - 3 * C * r ^ 30 -
      16 * (ℓ : ℝ) * (n : ℝ) - 2 * (n : ℝ) ≤ (#Gᶜ.edgeFinset : ℝ) := by
    linarith only [hB', hY', hRHS_ub, hMBD_big, hMBD_mono, hcard_r, hc0, hnc0]
  linarith only [hMle, hbad, h32_big]

end ClaimsSdiff

/-! ### 2. Claim 3.7: Empty Subgraphs (`N(B') ∩ B = ∅`, `G[D']`, `G[D₁]`, `G[D₁, B]`) -/

section ClaimEmptySets

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper for Claim 3.7: lower bound `#((B12 G u₁ u₂ ∪ B2 G u₁ u₂) ∩ B' G u₁ u₂ ℓ) ≥ ℓ + 1`. -/
private theorem card_B12_B2_inter_B'_ge {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    ℓ + 2 ≤ #((B12 G u₁ u₂ ∪ B2 G u₁ u₂) ∩ B' G u₁ u₂ ℓ) := by
  have hb_sdiff := claim_B_sdiff_B' hV hE hℓ hn hu_ne hdeg hβ hfree
  obtain ⟨hb12, hb1_sum, hB_eq, _, _, _, _⟩ := eq_using_c hV hu_ne hdeg hβ
  have hsub_B : B12 G u₁ u₂ ∪ B2 G u₁ u₂ ⊆ B G u₁ u₂ := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with h12 | h2
    · exact mem_B_iff.mpr ⟨(mem_B12_iff.mp h12).1.ne.symm, (mem_B12_iff.mp h12).2.ne.symm,
        Or.inl (mem_B12_iff.mp h12).1⟩
    · exact mem_B_iff.mpr ⟨(mem_B2_iff.mp h2).1, (mem_B2_iff.mp h2).2.1.ne.symm,
        Or.inr (mem_B2_iff.mp h2).2.1⟩
  have hdiff_sub : (B12 G u₁ u₂ ∪ B2 G u₁ u₂) \ ((B12 G u₁ u₂ ∪ B2 G u₁ u₂) ∩ B' G u₁ u₂ ℓ) ⊆
      B G u₁ u₂ \ B' G u₁ u₂ ℓ := by
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨hsub_B hx.1, fun hB' ↦ hx.2 (Finset.mem_inter.mpr ⟨hx.1, hB'⟩)⟩
  have hcard_union : #(B12 G u₁ u₂ ∪ B2 G u₁ u₂) = #(B12 G u₁ u₂) + #(B2 G u₁ u₂) :=
    Finset.card_union_of_disjoint (B2_disjoint_B12 G u₁ u₂).symm
  have hge_n : n ≤ #(B12 G u₁ u₂ ∪ B2 G u₁ u₂) := by omega
  have hcard_sdiff : #(B12 G u₁ u₂ ∪ B2 G u₁ u₂) - #((B12 G u₁ u₂ ∪ B2 G u₁ u₂) ∩ B' G u₁ u₂ ℓ) ≤
      #(B G u₁ u₂ \ B' G u₁ u₂ ℓ) := by
    have h1 := Finset.card_sdiff_add_card_inter (B12 G u₁ u₂ ∪ B2 G u₁ u₂) (B' G u₁ u₂ ℓ)
    have h2 := Finset.card_le_card hdiff_sub
    have hsub_sdiff : (B12 G u₁ u₂ ∪ B2 G u₁ u₂) \ B' G u₁ u₂ ℓ ⊆
        (B12 G u₁ u₂ ∪ B2 G u₁ u₂) \ ((B12 G u₁ u₂ ∪ B2 G u₁ u₂) ∩ B' G u₁ u₂ ℓ) := by
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hx.1, fun hi ↦ hx.2 (Finset.mem_inter.mp hi).2⟩
    have h3 := Finset.card_le_card hsub_sdiff
    omega
  set r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  obtain ⟨hr, hℓr, hr1500, hn_eq, _, hr12_eq⟩ := threshold_rpow_facts hℓ hn
  have hr : 500 * (ℓ : ℝ) ≤ r := hr
  have hr1500 : (1500 : ℝ) ≤ r := hr1500
  have hn_eq : (n : ℝ) = r ^ 20 := hn_eq
  have hr12_eq : (n : ℝ) ^ ((12 : ℝ) / 20) = r ^ 12 := hr12_eq
  have hsdiff_small : (#(B G u₁ u₂ \ B' G u₁ u₂ ℓ) : ℝ) + (ℓ : ℝ) + 2 ≤ (n : ℝ) := by
    rw [hr12_eq] at hb_sdiff
    rw [betaGtNConst_eq] at hb_sdiff
    rw [hn_eq]
    have hr0 : (0 : ℝ) ≤ r := by linarith only [hr1500]
    have h1 : 6 * (300 * (ℓ : ℝ)) * r ^ 12 ≤ 4 * r ^ 13 := by
      have h4r : 6 * (300 * (ℓ : ℝ)) ≤ 4 * r := by linarith only [hr]
      have hmul := mul_le_mul_of_nonneg_right h4r (pow_nonneg hr0 12)
      linarith only [hmul, show 4 * r * r ^ 12 = 4 * r ^ 13 by ring]
    have h2 : 4 * r ^ 13 + (ℓ : ℝ) + 2 ≤ r ^ 20 := by
      have hℓ2 : (ℓ : ℝ) + 2 ≤ r := by linarith only [hr, hℓr]
      have hr6 : (1 : ℝ) ≤ r ^ 6 := one_le_pow₀ (by linarith only [hr1500])
      have hr12 : (1 : ℝ) ≤ r ^ 12 := one_le_pow₀ (by linarith only [hr1500])
      have h3 : 5 * r ^ 13 ≤ r ^ 20 := by
        rw [show (20 : ℕ) = 13 + 7 by decide, pow_add]
        have hr7 : (5 : ℝ) ≤ r ^ 7 := by
          calc (5 : ℝ) ≤ 1500 := by norm_num
            _ ≤ r := hr1500
            _ = r * 1 := by ring
            _ ≤ r * r ^ 6 := mul_le_mul_of_nonneg_left hr6 hr0
            _ = r ^ 7 := by rw [← pow_succ']
        have hmul := mul_le_mul_of_nonneg_left hr7 (pow_nonneg hr0 13)
        linarith only [hmul, show r ^ 13 * 5 = 5 * r ^ 13 by ring]
      have h4 : (ℓ : ℝ) + 2 ≤ r ^ 13 := by
        calc (ℓ : ℝ) + 2 ≤ r := hℓ2
          _ = r * 1 := by ring
          _ ≤ r * r ^ 12 := mul_le_mul_of_nonneg_left hr12 hr0
          _ = r ^ 13 := by ring
      linarith only [h3, h4]
    linarith only [hb_sdiff, h1, h2]
  have hcast : (#(B G u₁ u₂ \ B' G u₁ u₂ ℓ) : ℝ) + (ℓ : ℝ) + 2 ≤
      (#(B12 G u₁ u₂ ∪ B2 G u₁ u₂) : ℝ) := by
    have : (n : ℝ) ≤ (#(B12 G u₁ u₂ ∪ B2 G u₁ u₂) : ℝ) := by exact_mod_cast hge_n
    linarith
  have hnat : #(B G u₁ u₂ \ B' G u₁ u₂ ℓ) + ℓ + 2 ≤ #(B12 G u₁ u₂ ∪ B2 G u₁ u₂) := by
    exact_mod_cast hcast
  omega

/-- Helper for Claim 3.7: lower bound `#(D' G u₁ u₂ ℓ) ≥ ℓ + 2`. -/
private theorem card_D'_ge {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    ℓ + 2 ≤ #(D' G u₁ u₂ ℓ) := by
  have hd_lb := claim_lower_bound_D hV hE hℓ hn hu_ne hdeg hβ hfree
  have hd_sdiff := claim_D_sdiff_D' hV hE hℓ hn hu_ne hdeg hβ hfree
  set r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  obtain ⟨hr, hℓr, hr1500, _, _, hr12_eq⟩ := threshold_rpow_facts hℓ hn
  have hr : 500 * (ℓ : ℝ) ≤ r := hr
  have hr1500 : (1500 : ℝ) ≤ r := hr1500
  have hr12_eq : (n : ℝ) ^ ((12 : ℝ) / 20) = r ^ 12 := hr12_eq
  have hd_r : r ^ 18 < (#(D G u₁ u₂) : ℝ) := by
    rw [show (18 : ℝ) / 20 = ((18 : ℕ) : ℝ) / 20 by norm_num, rpow_div_twenty_eq 18] at hd_lb
    exact hd_lb
  have hcard : #(D' G u₁ u₂ ℓ) + #(D G u₁ u₂ \ D' G u₁ u₂ ℓ) = #(D G u₁ u₂) := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card (D'_subset_D G u₁ u₂ ℓ)
  have hcast : (#(D' G u₁ u₂ ℓ) : ℝ) + (#(D G u₁ u₂ \ D' G u₁ u₂ ℓ) : ℝ) = (#(D G u₁ u₂) : ℝ) := by
    exact_mod_cast hcard
  have hdiff_lt : betaGtNConst ℓ * r ^ 12 + (ℓ : ℝ) + 2 < r ^ 18 := by
    rw [betaGtNConst_eq]
    have hr0 : (0 : ℝ) ≤ r := by linarith
    have h1 : 300 * (ℓ : ℝ) ≤ r := by linarith
    have h2 : (ℓ : ℝ) + 2 ≤ r := by linarith
    have h3 : (2 : ℝ) * r ^ 13 < r ^ 18 := by
      rw [show (18 : ℕ) = 13 + 5 by decide, pow_add]
      have hr4 : (1 : ℝ) ≤ r ^ 4 := one_le_pow₀ (by linarith)
      have hr5 : (2 : ℝ) < r ^ 5 := by
        calc (2 : ℝ) < 1500 := by norm_num
          _ ≤ r := hr1500
          _ = r * 1 := by ring
          _ ≤ r * r ^ 4 := mul_le_mul_of_nonneg_left hr4 hr0
          _ = r ^ 5 := by ring
      have hr13_pos : (0 : ℝ) < r ^ 13 := pow_pos (by linarith) 13
      have hmul := mul_lt_mul_of_pos_left hr5 hr13_pos
      linarith only [hmul, show r ^ 13 * 2 = 2 * r ^ 13 by ring]
    have h4 : 300 * (ℓ : ℝ) * r ^ 12 ≤ r ^ 13 := by
      rw [show (13 : ℕ) = 12 + 1 by decide, pow_add, pow_one]
      have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 12)
      linarith only [hmul, show r * r ^ 12 = r ^ 12 * r by ring]
    have h5 : (ℓ : ℝ) + 2 ≤ r ^ 13 := by
      have hr12 : (1 : ℝ) ≤ r ^ 12 := one_le_pow₀ (by linarith)
      calc (ℓ : ℝ) + 2 ≤ r := h2
        _ = r * 1 := by ring
        _ ≤ r * r ^ 12 := mul_le_mul_of_nonneg_left hr12 hr0
        _ = r ^ 13 := by ring
    linarith only [h3, h4, h5]
  rw [hr12_eq] at hd_sdiff
  have hlt : ((ℓ + 2 : ℕ) : ℝ) < (#(D' G u₁ u₂ ℓ) : ℝ) := by
    push_cast; linarith
  exact le_of_lt (by exact_mod_cast hlt)

/-- Helper for Claim 3.7: for `w ∈ D' G u₁ u₂ ℓ`, `w` has at least `4 ℓ` neighbors in
`B1 G u₁ u₂ ∪ B12 G u₁ u₂` and at least `4 ℓ` neighbors in `B2 G u₁ u₂ ∪ B12 G u₁ u₂`. -/
private theorem degOn_D'_sides_ge {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ w : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hw : w ∈ D' G u₁ u₂ ℓ) :
    4 * ℓ ≤ degOn G (B1 G u₁ u₂ ∪ B12 G u₁ u₂) w ∧
      4 * ℓ ≤ degOn G (B2 G u₁ u₂ ∪ B12 G u₁ u₂) w := by
  obtain ⟨hb12, _, hB_eq, _, _, _, _⟩ := eq_using_c hV hu_ne hdeg hβ
  have hd_lb := claim_lower_bound_D hV hE hℓ hn hu_ne hdeg hβ hfree
  set r : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
  obtain ⟨hr, hℓr, hr1500, _, _, _⟩ := threshold_rpow_facts hℓ hn
  have hr : 500 * (ℓ : ℝ) ≤ r := hr
  have hr1500 : (1500 : ℝ) ≤ r := hr1500
  have hd_r : r ^ 18 < (#(D G u₁ u₂) : ℝ) := by
    rw [show (18 : ℝ) / 20 = ((18 : ℕ) : ℝ) / 20 by norm_num, rpow_div_twenty_eq 18] at hd_lb
    exact hd_lb
  have h4l_b12 : 4 * ℓ ≤ #(B12 G u₁ u₂) := by
    have h1 : (4 * ℓ : ℝ) ≤ r ^ 18 := by
      have hr0 : (0 : ℝ) ≤ r := by linarith
      have hr17 : (1 : ℝ) ≤ r ^ 17 := one_le_pow₀ (by linarith)
      calc (4 * ℓ : ℝ) ≤ r := by linarith
        _ = r * 1 := by ring
        _ ≤ r * r ^ 17 := mul_le_mul_of_nonneg_left hr17 hr0
        _ = r ^ 18 := by ring
    have h4ld : 4 * ℓ ≤ #(D G u₁ u₂) := by exact_mod_cast le_of_lt (lt_of_le_of_lt h1 hd_r)
    have := (eq_using_c hV hu_ne hdeg hβ).2.2.2.2.1
    omega
  have hw_deg := (mem_D'_iff.mp hw).2
  have hB_sdiff1 : B G u₁ u₂ \ (B1 G u₁ u₂ ∪ B12 G u₁ u₂) = B2 G u₁ u₂ := by
    ext z
    simp only [Finset.mem_sdiff, mem_B_iff, Finset.mem_union, mem_B1_iff, mem_B12_iff,
      mem_B2_iff]
    constructor
    · rintro ⟨⟨hz1, hz2, h1 | h2⟩, hnot⟩
      · exact absurd (Or.inl ⟨hz2, h1, fun h ↦ hnot (Or.inr ⟨h1, h⟩)⟩) hnot
      · exact ⟨hz1, h2, fun h1 ↦ hnot (Or.inr ⟨h1, h2⟩)⟩
    · rintro ⟨hz1, hz2, hn1⟩
      refine ⟨⟨hz1, fun h ↦ G.ne_of_adj hz2 h.symm, Or.inr hz2⟩, ?_⟩
      rintro (⟨_, ha1, _⟩ | ⟨ha1, _⟩) <;> exact hn1 ha1
  have hB_sdiff2 : B G u₁ u₂ \ (B2 G u₁ u₂ ∪ B12 G u₁ u₂) = B1 G u₁ u₂ := by
    ext z
    simp only [Finset.mem_sdiff, mem_B_iff, Finset.mem_union, mem_B1_iff, mem_B12_iff,
      mem_B2_iff]
    constructor
    · rintro ⟨⟨hz1, hz2, h1 | h2⟩, hnot⟩
      · exact ⟨hz2, h1, fun h2 ↦ hnot (Or.inr ⟨h1, h2⟩)⟩
      · exact absurd (Or.inl ⟨hz1, h2, fun h1 ↦ hnot (Or.inr ⟨h1, h2⟩)⟩) hnot
    · rintro ⟨hz2, hz1, hn2⟩
      refine ⟨⟨fun h ↦ G.ne_of_adj hz1 h.symm, hz2, Or.inl hz1⟩, ?_⟩
      rintro (⟨_, ha2, _⟩ | ⟨_, ha2⟩) <;> exact hn2 ha2
  have hsplit1 : degOn G (B G u₁ u₂) w ≤
      degOn G (B1 G u₁ u₂ ∪ B12 G u₁ u₂) w + #(B2 G u₁ u₂) := by
    have hcov : G.neighborFinset w ∩ B G u₁ u₂ ⊆
        (G.neighborFinset w ∩ (B1 G u₁ u₂ ∪ B12 G u₁ u₂)) ∪ B2 G u₁ u₂ := by
      intro x hx
      rw [Finset.mem_inter] at hx
      by_cases h : x ∈ B1 G u₁ u₂ ∪ B12 G u₁ u₂
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx.1, h⟩)
      · have : x ∈ B G u₁ u₂ \ (B1 G u₁ u₂ ∪ B12 G u₁ u₂) := Finset.mem_sdiff.mpr ⟨hx.2, h⟩
        rw [hB_sdiff1] at this
        exact Finset.mem_union_right _ this
    simpa [degOn_def] using le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  have hsplit2 : degOn G (B G u₁ u₂) w ≤
      degOn G (B2 G u₁ u₂ ∪ B12 G u₁ u₂) w + #(B1 G u₁ u₂) := by
    have hcov : G.neighborFinset w ∩ B G u₁ u₂ ⊆
        (G.neighborFinset w ∩ (B2 G u₁ u₂ ∪ B12 G u₁ u₂)) ∪ B1 G u₁ u₂ := by
      intro x hx
      rw [Finset.mem_inter] at hx
      by_cases h : x ∈ B2 G u₁ u₂ ∪ B12 G u₁ u₂
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx.1, h⟩)
      · have : x ∈ B G u₁ u₂ \ (B2 G u₁ u₂ ∪ B12 G u₁ u₂) := Finset.mem_sdiff.mpr ⟨hx.2, h⟩
        rw [hB_sdiff2] at this
        exact Finset.mem_union_right _ this
    simpa [degOn_def] using le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  exact ⟨by omega, by omega⟩

/-- Part 1 of Claim 3.7 (L571–575, `fig: B' has neighbor in B`):
no vertex in `B'` is adjacent to any vertex in `B` (assuming `t₁ ∈ B1 ∪ B12`). -/
private theorem no_adj_B'_B1_or_B12 {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ t₁ t₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (ht₂ : t₂ ∈ B' G u₁ u₂ ℓ) (ht₁ : t₁ ∈ B1 G u₁ u₂ ∪ B12 G u₁ u₂) :
    ¬ G.Adj t₂ t₁ := by
  intro hadj
  have ht21 : t₂ ≠ t₁ := hadj.ne
  have ht₁_B : t₁ ∈ B G u₁ u₂ := by
    rcases Finset.mem_union.mp ht₁ with h1 | h12
    · exact mem_B_iff.mpr ⟨(mem_B1_iff.mp h1).2.1.ne.symm, (mem_B1_iff.mp h1).1,
        Or.inl (mem_B1_iff.mp h1).2.1⟩
    · exact mem_B_iff.mpr ⟨(mem_B12_iff.mp h12).1.ne.symm, (mem_B12_iff.mp h12).2.ne.symm,
        Or.inl (mem_B12_iff.mp h12).1⟩
  have hu₁t₁ : G.Adj u₁ t₁ := by
    rcases Finset.mem_union.mp ht₁ with h1 | h12
    · exact (mem_B1_iff.mp h1).2.1
    · exact (mem_B12_iff.mp h12).1
  set S : Finset V := ((B12 G u₁ u₂ ∪ B2 G u₁ u₂) ∩ B' G u₁ u₂ ℓ).erase t₁ |>.erase t₂
  have hS_card : ℓ - 1 ≤ #S := by
    have hge := card_B12_B2_inter_B'_ge hV hE hℓ hn hu_ne hdeg hβ hfree
    have h1 : #((B12 G u₁ u₂ ∪ B2 G u₁ u₂) ∩ B' G u₁ u₂ ℓ) ≤
        #(((B12 G u₁ u₂ ∪ B2 G u₁ u₂) ∩ B' G u₁ u₂ ℓ).erase t₁) + 1 := by
      have hp1 := Finset.pred_card_le_card_erase
        (s := (B12 G u₁ u₂ ∪ B2 G u₁ u₂) ∩ B' G u₁ u₂ ℓ) (a := t₁)
      omega
    have h2 : #(((B12 G u₁ u₂ ∪ B2 G u₁ u₂) ∩ B' G u₁ u₂ ℓ).erase t₁) ≤ #S + 1 := by
      have hp2 := Finset.pred_card_le_card_erase
        (s := ((B12 G u₁ u₂ ∪ B2 G u₁ u₂) ∩ B' G u₁ u₂ ℓ).erase t₁) (a := t₂)
      simpa [S] using Nat.sub_le_iff_le_add.mp hp2
    omega
  have : Nonempty V := ⟨t₁⟩
  obtain ⟨g, hg_mem, hg_inj⟩ := exists_inj_seq_of_card_ge hS_card
  let t : ℕ → V := fun i ↦ if i = 0 then t₂ else g (i - 1)
  have ht_B' : ∀ i ≤ ℓ - 1, t i ∈ B' G u₁ u₂ ℓ := fun i hi ↦ by
    cases i with
    | zero => simp [t, ht₂]
    | succ k =>
      have hm := hg_mem k (by omega)
      simp only [t, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact (Finset.mem_inter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))).2
  have ht_inj : ∀ a ≤ ℓ - 1, ∀ b ≤ ℓ - 1, t a = t b → a = b := fun a ha b hb hab ↦ by
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ k =>
        simp only [t, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hab
        have hm := hg_mem k (by omega)
        exact absurd hab.symm (Finset.mem_erase.mp hm).1
    | succ j =>
      cases b with
      | zero =>
        simp only [t, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hab
        have hm := hg_mem j (by omega)
        exact absurd hab (Finset.mem_erase.mp hm).1
      | succ k =>
        simp only [t, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hab
        congr 1; exact hg_inj j (by omega) k (by omega) hab
  have ht_end : t (ℓ - 1) ∈ B12 G u₁ u₂ ∪ B2 G u₁ u₂ := by
    have hm := hg_mem (ℓ - 2) (by omega)
    have hmem : t (ℓ - 1) ∈ (B12 G u₁ u₂ ∪ B2 G u₁ u₂) ∩ B' G u₁ u₂ ℓ := by
      have : ℓ - 1 = (ℓ - 2) + 1 := by omega
      rw [this]
      simp only [t, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
    exact (Finset.mem_inter.mp hmem).1
  have hu₂_end : G.Adj (t (ℓ - 1)) u₂ := by
    rcases Finset.mem_union.mp ht_end with h12 | h2
    · exact (mem_B12_iff.mp h12).2.symm
    · exact (mem_B2_iff.mp h2).2.1.symm
  have hdisjBD : Disjoint (B' G u₁ u₂ ℓ) (D G u₁ u₂) :=
    Finset.disjoint_of_subset_left (B'_subset_B G u₁ u₂ ℓ) (B_disjoint_D G u₁ u₂)
  have hdeg_t : ∀ i ≤ ℓ - 1, #(D G u₁ u₂) + 4 * ℓ ≤ 2 * degOn G (D G u₁ u₂) (t i) :=
    fun i hi ↦ (mem_B'_iff.mp (ht_B' i hi)).2
  obtain ⟨p, usedD, hp, hplen, _, hused_spec, hpsupp⟩ :=
    exists_alternating_path_of_common_nbrs hdisjBD t ∅ (ℓ - 1) ht_B' ht_inj
      (common_nbr_of_half_plus_two_ell hdeg_t (by simp; omega))
  have ht₁_not_p : t₁ ∉ p.support := fun hm ↦ by
    rcases hpsupp t₁ hm with hmU | ⟨i, hi, hti⟩
    · exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) ht₁_B (hused_spec t₁ hmU).1
    · cases i with
      | zero => exact ht21 hti.symm
      | succ k =>
        have hmk := hg_mem k (by omega)
        exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmk)).1 hti.symm
  let p0 : G.Walk t₁ (t (ℓ - 1)) := SimpleGraph.Walk.cons hadj.symm p
  have hp0 : p0.IsPath := SimpleGraph.Walk.IsPath.cons hp ht₁_not_p
  have hu_not_p0 : ∀ u : V, (u = u₁ ∨ u = u₂) → u ∉ p0.support := fun u hu hm ↦ by
    simp only [p0, SimpleGraph.Walk.support_cons, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · rcases hu with rfl | rfl
      · exact (mem_B_iff.mp ht₁_B).1 rfl
      · exact (mem_B_iff.mp ht₁_B).2.1 rfl
    · rcases hpsupp u hm' with hmU | ⟨i, hi, hui⟩
      · have huD := mem_D_iff.mp (hused_spec u hmU).1
        rcases hu with rfl | rfl
        · exact huD.1 rfl
        · exact huD.2.1 rfl
      · have huB := mem_B_iff.mp (B'_subset_B G u₁ u₂ ℓ (hui ▸ ht_B' i hi))
        rcases hu with rfl | rfl
        · exact huB.1 rfl
        · exact huB.2.1 rfl
  obtain ⟨q, hq, hqlen, _⟩ := extend_path_both_ends p0 hp0 hu₁t₁ hu₂_end hu_ne
    (hu_not_p0 u₁ (Or.inl rfl)) (hu_not_p0 u₂ (Or.inr rfl))
  rw [isEqualDegreePathFree_def] at hfree
  exact hfree hu_ne hdeg q hq (by simp [p0, hplen] at hqlen; omega)

/-- Helper for Part 4 of Claim 3.7 (L616, `fig: G[D_1,B] empty`):
no vertex in `D1` is adjacent to any vertex in `B1 ∪ B12`. -/
private theorem no_adj_D1_B1_or_B12 {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ p₁ t₁ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hp₁ : p₁ ∈ D1 G u₁ u₂ ℓ) (ht₁ : t₁ ∈ B1 G u₁ u₂ ∪ B12 G u₁ u₂) :
    ¬ G.Adj p₁ t₁ := by
  intro hadj1
  have hp1_deg : 2 ≤ #(G.neighborFinset p₁ ∩ D' G u₁ u₂ ℓ) := by
    simpa [degOn_def] using (mem_D1_iff.mp hp₁).2.2
  obtain ⟨w₂, hw₂_m⟩ := Finset.card_pos.mp (by omega : 0 < #(G.neighborFinset p₁ ∩ D' G u₁ u₂ ℓ))
  have hw₂_adj : G.Adj p₁ w₂ :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw₂_m).1
  have hw₂_D' : w₂ ∈ D' G u₁ u₂ ℓ := (Finset.mem_inter.mp hw₂_m).2
  have hp1_not_D' : p₁ ∉ D' G u₁ u₂ ℓ := (mem_D1_iff.mp hp₁).2.1
  have ht₁_B : t₁ ∈ B G u₁ u₂ := by
    rcases Finset.mem_union.mp ht₁ with h1 | h12
    · exact mem_B_iff.mpr ⟨(mem_B1_iff.mp h1).2.1.ne.symm, (mem_B1_iff.mp h1).1,
        Or.inl (mem_B1_iff.mp h1).2.1⟩
    · exact mem_B_iff.mpr ⟨(mem_B12_iff.mp h12).1.ne.symm, (mem_B12_iff.mp h12).2.ne.symm,
        Or.inl (mem_B12_iff.mp h12).1⟩
  have hu₁t₁ : G.Adj u₁ t₁ := by
    rcases Finset.mem_union.mp ht₁ with h1 | h12
    · exact (mem_B1_iff.mp h1).2.1
    · exact (mem_B12_iff.mp h12).1
  set S := (D' G u₁ u₂ ℓ).erase w₂
  have hS_card : ℓ - 2 ≤ #S := by
    have hge := card_D'_ge hV hE hℓ hn hu_ne hdeg hβ hfree
    rw [Finset.card_erase_of_mem hw₂_D']
    omega
  have : Nonempty V := ⟨p₁⟩
  obtain ⟨g, hg_mem, hg_inj⟩ := exists_inj_seq_of_card_ge hS_card
  let w : ℕ → V := fun i ↦ if i = 0 then w₂ else g (i - 1)
  have hw_mem : ∀ i ≤ ℓ - 2, w i ∈ D' G u₁ u₂ ℓ := fun i hi ↦ by
    cases i with
    | zero => simp [w, hw₂_D']
    | succ k =>
      simp only [w, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact Finset.mem_of_mem_erase (hg_mem k (by omega))
  have hw_inj : ∀ a ≤ ℓ - 2, ∀ b ≤ ℓ - 2, w a = w b → a = b := fun a ha b hb hab ↦ by
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ k =>
        simp only [w, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hab
        exact absurd hab.symm (Finset.mem_erase.mp (hg_mem k (by omega))).1
    | succ j =>
      cases b with
      | zero =>
        simp only [w, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hab
        exact absurd hab (Finset.mem_erase.mp (hg_mem j (by omega))).1
      | succ k =>
        simp only [w, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hab
        congr 1; exact hg_inj j (by omega) k (by omega) hab
  have hdisjDB : Disjoint (D' G u₁ u₂ ℓ) (B G u₁ u₂) :=
    Finset.disjoint_of_subset_left (D'_subset_D G u₁ u₂ ℓ) (B_disjoint_D G u₁ u₂).symm
  have hdeg_w : ∀ i ≤ ℓ - 2, #(B G u₁ u₂) + 4 * ℓ ≤ 2 * degOn G (B G u₁ u₂) (w i) :=
    fun i hi ↦ (mem_D'_iff.mp (hw_mem i hi)).2
  obtain ⟨p, usedB, hp, hplen, _, hused_spec, hpsupp⟩ :=
    exists_alternating_path_of_common_nbrs hdisjDB w {t₁} (ℓ - 2) hw_mem hw_inj
      (common_nbr_of_half_plus_two_ell hdeg_w (by simp; omega))
  have hp_in_D' : ∀ z ∈ p.support, z ∈ usedB ∨ z ∈ D' G u₁ u₂ ℓ := fun z hz ↦ by
    rcases hpsupp z hz with hmU | ⟨i, hi, hzi⟩
    · exact Or.inl hmU
    · exact Or.inr (hzi ▸ hw_mem i hi)
  have hp₁_not_p : p₁ ∉ p.support := fun hm ↦ by
    rcases hp_in_D' p₁ hm with hmU | hmD'
    · exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) (hused_spec p₁ hmU).1
        (D1_subset_D G u₁ u₂ ℓ hp₁)
    · exact hp1_not_D' hmD'
  let p0 : G.Walk p₁ (w (ℓ - 2)) := SimpleGraph.Walk.cons hw₂_adj p
  have hp0 : p0.IsPath := SimpleGraph.Walk.IsPath.cons hp hp₁_not_p
  have hd2 := (degOn_D'_sides_ge hV hE hℓ hn hu_ne hdeg hβ hfree (hw_mem (ℓ - 2) (le_refl _))).2
  have ht2_pos : 0 < #((G.neighborFinset (w (ℓ - 2)) ∩
      (B2 G u₁ u₂ ∪ B12 G u₁ u₂)) \ insert t₁ usedB) := by
    have h1 := Finset.card_sdiff_add_card_inter
      (G.neighborFinset (w (ℓ - 2)) ∩ (B2 G u₁ u₂ ∪ B12 G u₁ u₂)) (insert t₁ usedB)
    have h2 : #((G.neighborFinset (w (ℓ - 2)) ∩
        (B2 G u₁ u₂ ∪ B12 G u₁ u₂)) ∩ insert t₁ usedB) ≤ #(insert t₁ usedB) :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 : #(insert t₁ usedB) ≤ #usedB + 1 := Finset.card_insert_le _ _
    rw [← degOn_def] at h1; omega
  obtain ⟨t₂, ht₂_m⟩ := Finset.card_pos.mp ht2_pos
  have ht₂_not_ins : t₂ ∉ insert t₁ usedB := (Finset.mem_sdiff.mp ht₂_m).2
  have ht₁₂ : t₁ ≠ t₂ := fun h ↦ ht₂_not_ins (h ▸ Finset.mem_insert_self _ _)
  have ht₂_not : t₂ ∉ usedB := fun h ↦ ht₂_not_ins (Finset.mem_insert_of_mem h)
  have ht₂_adj : G.Adj (w (ℓ - 2)) t₂ :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₂_m).1).1
  have ht₂_S : t₂ ∈ B2 G u₁ u₂ ∪ B12 G u₁ u₂ :=
    (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₂_m).1).2
  have ht₂_B : t₂ ∈ B G u₁ u₂ := by
    rcases Finset.mem_union.mp ht₂_S with h2 | h12
    · exact mem_B_iff.mpr ⟨(mem_B2_iff.mp h2).1, (mem_B2_iff.mp h2).2.1.ne.symm,
        Or.inr (mem_B2_iff.mp h2).2.1⟩
    · exact mem_B_iff.mpr ⟨(mem_B12_iff.mp h12).1.ne.symm, (mem_B12_iff.mp h12).2.ne.symm,
        Or.inl (mem_B12_iff.mp h12).1⟩
  have hu₂t₂ : G.Adj u₂ t₂ := by
    rcases Finset.mem_union.mp ht₂_S with h2 | h12
    · exact (mem_B2_iff.mp h2).2.1
    · exact (mem_B12_iff.mp h12).2
  have ht₁_not_p0 : t₁ ∉ p0.support := fun hm ↦ by
    simp only [p0, SimpleGraph.Walk.support_cons, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) ht₁_B (D1_subset_D G u₁ u₂ ℓ hp₁)
    · rcases hp_in_D' t₁ hm' with hmU | hmD'
      · exact (hused_spec t₁ hmU).2 (Finset.mem_singleton_self _)
      · exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) ht₁_B (D'_subset_D G u₁ u₂ ℓ hmD')
  have ht₂_not_p0 : t₂ ∉ p0.support := fun hm ↦ by
    simp only [p0, SimpleGraph.Walk.support_cons, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) ht₂_B (D1_subset_D G u₁ u₂ ℓ hp₁)
    · rcases hp_in_D' t₂ hm' with hmU | hmD'
      · exact ht₂_not hmU
      · exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) ht₂_B (D'_subset_D G u₁ u₂ ℓ hmD')
  have hu_not_p0 : ∀ u : V, (u = u₁ ∨ u = u₂) → u ∉ p0.support := fun u hu hm ↦ by
    simp only [p0, SimpleGraph.Walk.support_cons, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · have huD := mem_D_iff.mp (D1_subset_D G u₁ u₂ ℓ hp₁)
      rcases hu with rfl | rfl <;> tauto
    · rcases hp_in_D' u hm' with hmU | hmD'
      · have huB := mem_B_iff.mp (hused_spec u hmU).1
        rcases hu with rfl | rfl <;> tauto
      · have huD := mem_D_iff.mp (D'_subset_D G u₁ u₂ ℓ hmD')
        rcases hu with rfl | rfl <;> tauto
  obtain ⟨q, hq, hqlen⟩ := extend_path_two_steps_each_end p0 hp0
    hu₁t₁ hadj1.symm ht₂_adj hu₂t₂.symm hu_ne ht₁₂
    (mem_B_iff.mp ht₂_B).1.symm (mem_B_iff.mp ht₁_B).2.1.symm
    (hu_not_p0 u₁ (Or.inl rfl)) (hu_not_p0 u₂ (Or.inr rfl)) ht₁_not_p0 ht₂_not_p0
  rw [isEqualDegreePathFree_def] at hfree
  exact hfree hu_ne hdeg q hq (by simp [p0, hplen] at hqlen; omega)

/-- Claim 3.7 (`claim: empty sets`, L564–617):
1. For every `t ∈ B'`, `N(t) ∩ B = ∅`;
2. `G[D']` has no edges;
3. `G[D₁]` has no edges;
4. `G[D₁, B]` has no edges. -/
theorem claim_empty_sets {G : SimpleGraph V} [DecidableRel G.Adj]
    {u₁ u₂ : V} {n ℓ : ℕ}
    (hV : Fintype.card V = 2 * n + 1) (hE : n ^ 2 + n ≤ #G.edgeFinset)
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n)
    (hu_ne : u₁ ≠ u₂) (hdeg : G.degree u₁ = G.degree u₂) (hβ : n < G.degree u₁)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    (∀ t ∈ B' G u₁ u₂ ℓ, Disjoint (G.neighborFinset t) (B G u₁ u₂)) ∧
      (∀ w₁ ∈ D' G u₁ u₂ ℓ, ∀ w₂ ∈ D' G u₁ u₂ ℓ, ¬ G.Adj w₁ w₂) ∧
      (∀ p₁ ∈ D1 G u₁ u₂ ℓ, ∀ p₂ ∈ D1 G u₁ u₂ ℓ, ¬ G.Adj p₁ p₂) ∧
      (∀ p₁ ∈ D1 G u₁ u₂ ℓ, ∀ t₁ ∈ B G u₁ u₂, ¬ G.Adj p₁ t₁) := by
  have hpart1 : ∀ t₂ ∈ B' G u₁ u₂ ℓ, Disjoint (G.neighborFinset t₂) (B G u₁ u₂) := by
    intro t₂ ht₂
    rw [Finset.disjoint_left]
    intro t₁ ht₁N ht₁B
    have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp ht₁N
    by_cases h1 : t₁ ∈ B1 G u₁ u₂ ∪ B12 G u₁ u₂
    · exact no_adj_B'_B1_or_B12 hV hE hℓ hn hu_ne hdeg hβ hfree ht₂ h1 hadj
    · have ht₁B2 : t₁ ∈ B2 G u₁ u₂ := by
        have hB := mem_B_iff.mp ht₁B
        simp only [Finset.mem_union, mem_B1_iff, mem_B12_iff, not_or] at h1
        have hnot1 : ¬ G.Adj u₁ t₁ := fun ha ↦ by
          by_cases ha2 : G.Adj u₂ t₁
          · exact h1.2 ⟨ha, ha2⟩
          · exact h1.1 ⟨hB.2.1, ha, ha2⟩
        exact mem_B2_iff.mpr ⟨hB.1, hB.2.2.resolve_left hnot1, hnot1⟩
      have ht₂' : t₂ ∈ B' G u₂ u₁ ℓ := by rwa [B'_swap]
      have ht₁' : t₁ ∈ B1 G u₂ u₁ ∪ B12 G u₂ u₁ := by
        rw [B1_swap, B12_swap]; exact Finset.mem_union_left _ ht₁B2
      exact no_adj_B'_B1_or_B12 hV hE hℓ hn hu_ne.symm hdeg.symm (hdeg ▸ hβ) hfree ht₂' ht₁' hadj
  have hpart2 : ∀ w₁ ∈ D' G u₁ u₂ ℓ, ∀ w₂ ∈ D' G u₁ u₂ ℓ, ¬ G.Adj w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂ hadj12
    have hw12 : w₁ ≠ w₂ := hadj12.ne
    set S := ((D' G u₁ u₂ ℓ).erase w₁).erase w₂
    have hS_card : ℓ - 2 ≤ #S := by
      have hge := card_D'_ge hV hE hℓ hn hu_ne hdeg hβ hfree
      have h2 : w₂ ∈ (D' G u₁ u₂ ℓ).erase w₁ := Finset.mem_erase.mpr ⟨hw12.symm, hw₂⟩
      rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem hw₁]
      omega
    have : Nonempty V := ⟨w₁⟩
    obtain ⟨g, hg_mem, hg_inj⟩ := exists_inj_seq_of_card_ge hS_card
    let w : ℕ → V := fun i ↦ if i = 0 then w₂ else g (i - 1)
    have hw_mem : ∀ i ≤ ℓ - 2, w i ∈ D' G u₁ u₂ ℓ := fun i hi ↦ by
      cases i with
      | zero => simp [w, hw₂]
      | succ k =>
        have hm := hg_mem k (by omega)
        simp only [w, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
    have hw_inj : ∀ a ≤ ℓ - 2, ∀ b ≤ ℓ - 2, w a = w b → a = b := fun a ha b hb hab ↦ by
      cases a with
      | zero =>
        cases b with
        | zero => rfl
        | succ k =>
          simp only [w, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hab
          exact absurd hab.symm (Finset.mem_erase.mp (hg_mem k (by omega))).1
      | succ j =>
        cases b with
        | zero =>
          simp only [w, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hab
          exact absurd hab (Finset.mem_erase.mp (hg_mem j (by omega))).1
        | succ k =>
          simp only [w, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hab
          congr 1; exact hg_inj j (by omega) k (by omega) hab
    have hdisjDB : Disjoint (D' G u₁ u₂ ℓ) (B G u₁ u₂) :=
      Finset.disjoint_of_subset_left (D'_subset_D G u₁ u₂ ℓ) (B_disjoint_D G u₁ u₂).symm
    have hdeg_w : ∀ i ≤ ℓ - 2, #(B G u₁ u₂) + 4 * ℓ ≤ 2 * degOn G (B G u₁ u₂) (w i) :=
      fun i hi ↦ (mem_D'_iff.mp (hw_mem i hi)).2
    obtain ⟨p, usedB, hp, hplen, _, hused_spec, hpsupp⟩ :=
      exists_alternating_path_of_common_nbrs hdisjDB w ∅ (ℓ - 2) hw_mem hw_inj
        (common_nbr_of_half_plus_two_ell hdeg_w (by simp; omega))
    have hw₁_not_p : w₁ ∉ p.support := fun hm ↦ by
      rcases hpsupp w₁ hm with hmU | ⟨i, hi, hwi⟩
      · exact Finset.disjoint_left.mp hdisjDB hw₁ (hused_spec w₁ hmU).1
      · cases i with
        | zero => exact hw12 hwi
        | succ k =>
          exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hg_mem k (by omega)))).1 hwi.symm
    let p0 : G.Walk w₁ (w (ℓ - 2)) := SimpleGraph.Walk.cons hadj12 p
    have hp0 : p0.IsPath := SimpleGraph.Walk.IsPath.cons hp hw₁_not_p
    have hd1 := (degOn_D'_sides_ge hV hE hℓ hn hu_ne hdeg hβ hfree hw₁).1
    have hd2 := (degOn_D'_sides_ge hV hE hℓ hn hu_ne hdeg hβ hfree (hw_mem (ℓ - 2) (le_refl _))).2
    have ht1_pos : 0 < #((G.neighborFinset w₁ ∩ (B1 G u₁ u₂ ∪ B12 G u₁ u₂)) \ usedB) := by
      have h1 := Finset.card_sdiff_add_card_inter
        (G.neighborFinset w₁ ∩ (B1 G u₁ u₂ ∪ B12 G u₁ u₂)) usedB
      have h2 : #((G.neighborFinset w₁ ∩ (B1 G u₁ u₂ ∪ B12 G u₁ u₂)) ∩ usedB) ≤ #usedB :=
        Finset.card_le_card Finset.inter_subset_right
      rw [← degOn_def] at h1; omega
    obtain ⟨t₁, ht₁_m⟩ := Finset.card_pos.mp ht1_pos
    have ht₁_not : t₁ ∉ usedB := (Finset.mem_sdiff.mp ht₁_m).2
    have ht₁_adj : G.Adj w₁ t₁ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₁_m).1).1
    have ht₁_S : t₁ ∈ B1 G u₁ u₂ ∪ B12 G u₁ u₂ :=
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₁_m).1).2
    have ht₁_B : t₁ ∈ B G u₁ u₂ := by
      rcases Finset.mem_union.mp ht₁_S with h1 | h12
      · exact mem_B_iff.mpr ⟨(mem_B1_iff.mp h1).2.1.ne.symm, (mem_B1_iff.mp h1).1,
          Or.inl (mem_B1_iff.mp h1).2.1⟩
      · exact mem_B_iff.mpr ⟨(mem_B12_iff.mp h12).1.ne.symm, (mem_B12_iff.mp h12).2.ne.symm,
          Or.inl (mem_B12_iff.mp h12).1⟩
    have hu₁t₁ : G.Adj u₁ t₁ := by
      rcases Finset.mem_union.mp ht₁_S with h1 | h12
      · exact (mem_B1_iff.mp h1).2.1
      · exact (mem_B12_iff.mp h12).1
    have ht2_pos : 0 < #((G.neighborFinset (w (ℓ - 2)) ∩
        (B2 G u₁ u₂ ∪ B12 G u₁ u₂)) \ insert t₁ usedB) := by
      have h1 := Finset.card_sdiff_add_card_inter
        (G.neighborFinset (w (ℓ - 2)) ∩ (B2 G u₁ u₂ ∪ B12 G u₁ u₂)) (insert t₁ usedB)
      have h2 : #((G.neighborFinset (w (ℓ - 2)) ∩
          (B2 G u₁ u₂ ∪ B12 G u₁ u₂)) ∩ insert t₁ usedB) ≤ #(insert t₁ usedB) :=
        Finset.card_le_card Finset.inter_subset_right
      have h3 : #(insert t₁ usedB) ≤ #usedB + 1 := Finset.card_insert_le _ _
      rw [← degOn_def] at h1; omega
    obtain ⟨t₂, ht₂_m⟩ := Finset.card_pos.mp ht2_pos
    have ht₂_not_ins : t₂ ∉ insert t₁ usedB := (Finset.mem_sdiff.mp ht₂_m).2
    have ht₁₂ : t₁ ≠ t₂ := fun h ↦ ht₂_not_ins (h ▸ Finset.mem_insert_self _ _)
    have ht₂_not : t₂ ∉ usedB := fun h ↦ ht₂_not_ins (Finset.mem_insert_of_mem h)
    have ht₂_adj : G.Adj (w (ℓ - 2)) t₂ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₂_m).1).1
    have ht₂_S : t₂ ∈ B2 G u₁ u₂ ∪ B12 G u₁ u₂ :=
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₂_m).1).2
    have ht₂_B : t₂ ∈ B G u₁ u₂ := by
      rcases Finset.mem_union.mp ht₂_S with h2 | h12
      · exact mem_B_iff.mpr ⟨(mem_B2_iff.mp h2).1, (mem_B2_iff.mp h2).2.1.ne.symm,
          Or.inr (mem_B2_iff.mp h2).2.1⟩
      · exact mem_B_iff.mpr ⟨(mem_B12_iff.mp h12).1.ne.symm, (mem_B12_iff.mp h12).2.ne.symm,
          Or.inl (mem_B12_iff.mp h12).1⟩
    have hu₂t₂ : G.Adj u₂ t₂ := by
      rcases Finset.mem_union.mp ht₂_S with h2 | h12
      · exact (mem_B2_iff.mp h2).2.1
      · exact (mem_B12_iff.mp h12).2
    have ht₁_not_p0 : t₁ ∉ p0.support := by
      simp only [p0, SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      refine ⟨fun h ↦ Finset.disjoint_left.mp hdisjDB hw₁ (h ▸ ht₁_B), fun hm ↦ ?_⟩
      rcases hpsupp t₁ hm with hmU | ⟨i, hi, hti⟩
      · exact ht₁_not hmU
      · exact Finset.disjoint_left.mp hdisjDB (hw_mem i hi) (hti ▸ ht₁_B)
    have ht₂_not_p0 : t₂ ∉ p0.support := by
      simp only [p0, SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      refine ⟨fun h ↦ Finset.disjoint_left.mp hdisjDB hw₁ (h ▸ ht₂_B), fun hm ↦ ?_⟩
      rcases hpsupp t₂ hm with hmU | ⟨i, hi, hti⟩
      · exact ht₂_not hmU
      · exact Finset.disjoint_left.mp hdisjDB (hw_mem i hi) (hti ▸ ht₂_B)
    have hu_not_p0 : ∀ u : V, (u = u₁ ∨ u = u₂) → u ∉ p0.support := fun u hu hm ↦ by
      simp only [p0, SimpleGraph.Walk.support_cons, List.mem_cons] at hm
      rcases hm with rfl | hm'
      · have huD := mem_D_iff.mp (D'_subset_D G u₁ u₂ ℓ hw₁)
        rcases hu with rfl | rfl <;> tauto
      · rcases hpsupp u hm' with hmU | ⟨i, hi, hui⟩
        · have huB := mem_B_iff.mp (hused_spec u hmU).1
          rcases hu with rfl | rfl <;> tauto
        · have huD := mem_D_iff.mp (D'_subset_D G u₁ u₂ ℓ (hui ▸ hw_mem i hi))
          rcases hu with rfl | rfl <;> tauto
    obtain ⟨q, hq, hqlen⟩ := extend_path_two_steps_each_end p0 hp0
      hu₁t₁ ht₁_adj.symm ht₂_adj hu₂t₂.symm hu_ne ht₁₂
      (mem_B_iff.mp ht₂_B).1.symm (mem_B_iff.mp ht₁_B).2.1.symm
      (hu_not_p0 u₁ (Or.inl rfl)) (hu_not_p0 u₂ (Or.inr rfl)) ht₁_not_p0 ht₂_not_p0
    rw [isEqualDegreePathFree_def] at hfree
    exact hfree hu_ne hdeg q hq (by simp [p0, hplen] at hqlen; omega)
  have hpart3 : ∀ p₁ ∈ D1 G u₁ u₂ ℓ, ∀ p₂ ∈ D1 G u₁ u₂ ℓ, ¬ G.Adj p₁ p₂ := by
    intro p₁ hp₁ p₂ hp₂ hadj12
    have hp12 : p₁ ≠ p₂ := hadj12.ne
    have hD1_not_D' : Disjoint (D1 G u₁ u₂ ℓ) (D' G u₁ u₂ ℓ) :=
      (D_partition G u₁ u₂ ℓ).1.symm
    have hp1_deg : 2 ≤ #(G.neighborFinset p₁ ∩ D' G u₁ u₂ ℓ) := by
      simpa [degOn_def] using (mem_D1_iff.mp hp₁).2.2
    have hp2_deg : 2 ≤ #(G.neighborFinset p₂ ∩ D' G u₁ u₂ ℓ) := by
      simpa [degOn_def] using (mem_D1_iff.mp hp₂).2.2
    obtain ⟨w₁, hw₁_m⟩ :=
      Finset.card_pos.mp (by omega : 0 < #(G.neighborFinset p₁ ∩ D' G u₁ u₂ ℓ))
    have hw₁_adj : G.Adj p₁ w₁ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw₁_m).1
    have hw₁_D' : w₁ ∈ D' G u₁ u₂ ℓ := (Finset.mem_inter.mp hw₁_m).2
    have hw₂_pos : 0 < #((G.neighborFinset p₂ ∩ D' G u₁ u₂ ℓ).erase w₁) := by
      have := Finset.pred_card_le_card_erase (s := G.neighborFinset p₂ ∩ D' G u₁ u₂ ℓ) (a := w₁)
      omega
    obtain ⟨w₂, hw₂_m⟩ := Finset.card_pos.mp hw₂_pos
    have hw12 : w₁ ≠ w₂ := (Finset.mem_erase.mp hw₂_m).1.symm
    have hw₂_adj : G.Adj p₂ w₂ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp
        (Finset.mem_inter.mp (Finset.mem_of_mem_erase hw₂_m)).1
    have hw₂_D' : w₂ ∈ D' G u₁ u₂ ℓ :=
      (Finset.mem_inter.mp (Finset.mem_of_mem_erase hw₂_m)).2
    have hp1_not_D' : p₁ ∉ D' G u₁ u₂ ℓ := (mem_D1_iff.mp hp₁).2.1
    have hp2_not_D' : p₂ ∉ D' G u₁ u₂ ℓ := (mem_D1_iff.mp hp₂).2.1
    set S := ((D' G u₁ u₂ ℓ).erase w₁).erase w₂
    have hS_card : ℓ - 3 ≤ #S := by
      have hge := card_D'_ge hV hE hℓ hn hu_ne hdeg hβ hfree
      have h2 : w₂ ∈ (D' G u₁ u₂ ℓ).erase w₁ := Finset.mem_erase.mpr ⟨hw12.symm, hw₂_D'⟩
      rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem hw₁_D']
      omega
    have : Nonempty V := ⟨p₁⟩
    obtain ⟨g, hg_mem, hg_inj⟩ := exists_inj_seq_of_card_ge hS_card
    let w : ℕ → V := fun i ↦ if i = 0 then w₂ else g (i - 1)
    have hw_mem : ∀ i ≤ ℓ - 3, w i ∈ D' G u₁ u₂ ℓ := fun i hi ↦ by
      cases i with
      | zero => simp [w, hw₂_D']
      | succ k =>
        have hm := hg_mem k (by omega)
        simp only [w, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
    have hw_inj : ∀ a ≤ ℓ - 3, ∀ b ≤ ℓ - 3, w a = w b → a = b := fun a ha b hb hab ↦ by
      cases a with
      | zero =>
        cases b with
        | zero => rfl
        | succ k =>
          simp only [w, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hab
          exact absurd hab.symm (Finset.mem_erase.mp (hg_mem k (by omega))).1
      | succ j =>
        cases b with
        | zero =>
          simp only [w, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hab
          exact absurd hab (Finset.mem_erase.mp (hg_mem j (by omega))).1
        | succ k =>
          simp only [w, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hab
          congr 1; exact hg_inj j (by omega) k (by omega) hab
    have hdisjDB : Disjoint (D' G u₁ u₂ ℓ) (B G u₁ u₂) :=
      Finset.disjoint_of_subset_left (D'_subset_D G u₁ u₂ ℓ) (B_disjoint_D G u₁ u₂).symm
    have hdeg_w : ∀ i ≤ ℓ - 3, #(B G u₁ u₂) + 4 * ℓ ≤ 2 * degOn G (B G u₁ u₂) (w i) :=
      fun i hi ↦ (mem_D'_iff.mp (hw_mem i hi)).2
    obtain ⟨p, usedB, hp, hplen, _, hused_spec, hpsupp⟩ :=
      exists_alternating_path_of_common_nbrs hdisjDB w ∅ (ℓ - 3) hw_mem hw_inj
        (common_nbr_of_half_plus_two_ell hdeg_w (by simp; omega))
    have hp_in_D' : ∀ z ∈ p.support, z ∈ usedB ∨ z ∈ D' G u₁ u₂ ℓ := fun z hz ↦ by
      rcases hpsupp z hz with hmU | ⟨i, hi, hzi⟩
      · exact Or.inl hmU
      · exact Or.inr (hzi ▸ hw_mem i hi)
    have hp_not_p : ∀ q ∈ D1 G u₁ u₂ ℓ, q ∉ p.support := fun q hq hm ↦ by
      rcases hp_in_D' q hm with hmU | hmD'
      · exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) (hused_spec q hmU).1
          (D1_subset_D G u₁ u₂ ℓ hq)
      · exact (mem_D1_iff.mp hq).2.1 hmD'
    have hw₁_not_p : w₁ ∉ p.support := fun hm ↦ by
      rcases hpsupp w₁ hm with hmU | ⟨i, hi, hwi⟩
      · exact Finset.disjoint_left.mp hdisjDB hw₁_D' (hused_spec w₁ hmU).1
      · cases i with
        | zero => exact hw12 hwi
        | succ k =>
          exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hg_mem k (by omega)))).1 hwi.symm
    let p_mid : G.Walk p₂ (w (ℓ - 3)) := SimpleGraph.Walk.cons hw₂_adj p
    have hp_mid : p_mid.IsPath := SimpleGraph.Walk.IsPath.cons hp (hp_not_p p₂ hp₂)
    have hp1_not_pmid : p₁ ∉ p_mid.support := by
      simp only [p_mid, SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      exact ⟨hp12, hp_not_p p₁ hp₁⟩
    let p_mid2 : G.Walk p₁ (w (ℓ - 3)) := SimpleGraph.Walk.cons hadj12 p_mid
    have hp_mid2 : p_mid2.IsPath := SimpleGraph.Walk.IsPath.cons hp_mid hp1_not_pmid
    have hw₁_not_pmid2 : w₁ ∉ p_mid2.support := by
      simp only [p_mid2, p_mid, SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      refine ⟨fun h ↦ hp1_not_D' (h ▸ hw₁_D'), fun h ↦ hp2_not_D' (h ▸ hw₁_D'), hw₁_not_p⟩
    let p0 : G.Walk w₁ (w (ℓ - 3)) := SimpleGraph.Walk.cons hw₁_adj.symm p_mid2
    have hp0 : p0.IsPath := SimpleGraph.Walk.IsPath.cons hp_mid2 hw₁_not_pmid2
    have hd1 := (degOn_D'_sides_ge hV hE hℓ hn hu_ne hdeg hβ hfree hw₁_D').1
    have hd2 := (degOn_D'_sides_ge hV hE hℓ hn hu_ne hdeg hβ hfree (hw_mem (ℓ - 3) (le_refl _))).2
    have ht1_pos : 0 < #((G.neighborFinset w₁ ∩ (B1 G u₁ u₂ ∪ B12 G u₁ u₂)) \ usedB) := by
      have h1 := Finset.card_sdiff_add_card_inter
        (G.neighborFinset w₁ ∩ (B1 G u₁ u₂ ∪ B12 G u₁ u₂)) usedB
      have h2 : #((G.neighborFinset w₁ ∩ (B1 G u₁ u₂ ∪ B12 G u₁ u₂)) ∩ usedB) ≤ #usedB :=
        Finset.card_le_card Finset.inter_subset_right
      rw [← degOn_def] at h1; omega
    obtain ⟨t₁, ht₁_m⟩ := Finset.card_pos.mp ht1_pos
    have ht₁_not : t₁ ∉ usedB := (Finset.mem_sdiff.mp ht₁_m).2
    have ht₁_adj : G.Adj w₁ t₁ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₁_m).1).1
    have ht₁_S : t₁ ∈ B1 G u₁ u₂ ∪ B12 G u₁ u₂ :=
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₁_m).1).2
    have ht₁_B : t₁ ∈ B G u₁ u₂ := by
      rcases Finset.mem_union.mp ht₁_S with h1 | h12
      · exact mem_B_iff.mpr ⟨(mem_B1_iff.mp h1).2.1.ne.symm, (mem_B1_iff.mp h1).1,
          Or.inl (mem_B1_iff.mp h1).2.1⟩
      · exact mem_B_iff.mpr ⟨(mem_B12_iff.mp h12).1.ne.symm, (mem_B12_iff.mp h12).2.ne.symm,
          Or.inl (mem_B12_iff.mp h12).1⟩
    have hu₁t₁ : G.Adj u₁ t₁ := by
      rcases Finset.mem_union.mp ht₁_S with h1 | h12
      · exact (mem_B1_iff.mp h1).2.1
      · exact (mem_B12_iff.mp h12).1
    have ht2_pos : 0 < #((G.neighborFinset (w (ℓ - 3)) ∩
        (B2 G u₁ u₂ ∪ B12 G u₁ u₂)) \ insert t₁ usedB) := by
      have h1 := Finset.card_sdiff_add_card_inter
        (G.neighborFinset (w (ℓ - 3)) ∩ (B2 G u₁ u₂ ∪ B12 G u₁ u₂)) (insert t₁ usedB)
      have h2 : #((G.neighborFinset (w (ℓ - 3)) ∩
          (B2 G u₁ u₂ ∪ B12 G u₁ u₂)) ∩ insert t₁ usedB) ≤ #(insert t₁ usedB) :=
        Finset.card_le_card Finset.inter_subset_right
      have h3 : #(insert t₁ usedB) ≤ #usedB + 1 := Finset.card_insert_le _ _
      rw [← degOn_def] at h1; omega
    obtain ⟨t₂, ht₂_m⟩ := Finset.card_pos.mp ht2_pos
    have ht₂_not_ins : t₂ ∉ insert t₁ usedB := (Finset.mem_sdiff.mp ht₂_m).2
    have ht₁₂ : t₁ ≠ t₂ := fun h ↦ ht₂_not_ins (h ▸ Finset.mem_insert_self _ _)
    have ht₂_not : t₂ ∉ usedB := fun h ↦ ht₂_not_ins (Finset.mem_insert_of_mem h)
    have ht₂_adj : G.Adj (w (ℓ - 3)) t₂ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₂_m).1).1
    have ht₂_S : t₂ ∈ B2 G u₁ u₂ ∪ B12 G u₁ u₂ :=
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp ht₂_m).1).2
    have ht₂_B : t₂ ∈ B G u₁ u₂ := by
      rcases Finset.mem_union.mp ht₂_S with h2 | h12
      · exact mem_B_iff.mpr ⟨(mem_B2_iff.mp h2).1, (mem_B2_iff.mp h2).2.1.ne.symm,
          Or.inr (mem_B2_iff.mp h2).2.1⟩
      · exact mem_B_iff.mpr ⟨(mem_B12_iff.mp h12).1.ne.symm, (mem_B12_iff.mp h12).2.ne.symm,
          Or.inl (mem_B12_iff.mp h12).1⟩
    have hu₂t₂ : G.Adj u₂ t₂ := by
      rcases Finset.mem_union.mp ht₂_S with h2 | h12
      · exact (mem_B2_iff.mp h2).2.1
      · exact (mem_B12_iff.mp h12).2
    have hnot_p0 : ∀ t ∈ B G u₁ u₂, t ∉ usedB → t ∉ p0.support := fun t htB htU hm ↦ by
      simp only [p0, p_mid2, p_mid, SimpleGraph.Walk.support_cons, List.mem_cons] at hm
      rcases hm with rfl | rfl | rfl | hm'
      · exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) htB (D'_subset_D G u₁ u₂ ℓ hw₁_D')
      · exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) htB (D1_subset_D G u₁ u₂ ℓ hp₁)
      · exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) htB (D1_subset_D G u₁ u₂ ℓ hp₂)
      · rcases hp_in_D' t hm' with hmU' | hmD'
        · exact htU hmU'
        · exact Finset.disjoint_left.mp (B_disjoint_D G u₁ u₂) htB (D'_subset_D G u₁ u₂ ℓ hmD')
    have hu_not_p0 : ∀ u : V, (u = u₁ ∨ u = u₂) → u ∉ p0.support := fun u hu hm ↦ by
      simp only [p0, p_mid2, p_mid, SimpleGraph.Walk.support_cons, List.mem_cons] at hm
      rcases hm with rfl | rfl | rfl | hm'
      · have huD := mem_D_iff.mp (D'_subset_D G u₁ u₂ ℓ hw₁_D')
        rcases hu with rfl | rfl <;> tauto
      · have huD := mem_D_iff.mp (D1_subset_D G u₁ u₂ ℓ hp₁)
        rcases hu with rfl | rfl <;> tauto
      · have huD := mem_D_iff.mp (D1_subset_D G u₁ u₂ ℓ hp₂)
        rcases hu with rfl | rfl <;> tauto
      · rcases hp_in_D' u hm' with hmU | hmD'
        · have huB := mem_B_iff.mp (hused_spec u hmU).1
          rcases hu with rfl | rfl <;> tauto
        · have huD := mem_D_iff.mp (D'_subset_D G u₁ u₂ ℓ hmD')
          rcases hu with rfl | rfl <;> tauto
    obtain ⟨q, hq, hqlen⟩ := extend_path_two_steps_each_end p0 hp0
      hu₁t₁ ht₁_adj.symm ht₂_adj hu₂t₂.symm hu_ne ht₁₂
      (mem_B_iff.mp ht₂_B).1.symm (mem_B_iff.mp ht₁_B).2.1.symm
      (hu_not_p0 u₁ (Or.inl rfl)) (hu_not_p0 u₂ (Or.inr rfl))
      (hnot_p0 t₁ ht₁_B ht₁_not) (hnot_p0 t₂ ht₂_B ht₂_not)
    rw [isEqualDegreePathFree_def] at hfree
    exact hfree hu_ne hdeg q hq (by simp [p0, p_mid2, p_mid, hplen] at hqlen; omega)
  have hpart4 : ∀ p₁ ∈ D1 G u₁ u₂ ℓ, ∀ t₁ ∈ B G u₁ u₂, ¬ G.Adj p₁ t₁ := by
    intro p₁ hp₁ t₁ ht₁B
    by_cases h1 : t₁ ∈ B1 G u₁ u₂ ∪ B12 G u₁ u₂
    · exact no_adj_D1_B1_or_B12 hV hE hℓ hn hu_ne hdeg hβ hfree hp₁ h1
    · have ht₁B2 : t₁ ∈ B2 G u₁ u₂ := by
        have hB := mem_B_iff.mp ht₁B
        simp only [Finset.mem_union, mem_B1_iff, mem_B12_iff, not_or] at h1
        have hnot1 : ¬ G.Adj u₁ t₁ := fun ha ↦ by
          by_cases ha2 : G.Adj u₂ t₁
          · exact h1.2 ⟨ha, ha2⟩
          · exact h1.1 ⟨hB.2.1, ha, ha2⟩
        exact mem_B2_iff.mpr ⟨hB.1, hB.2.2.resolve_left hnot1, hnot1⟩
      have hp₁' : p₁ ∈ D1 G u₂ u₁ ℓ := by rwa [D1_swap]
      have ht₁' : t₁ ∈ B1 G u₂ u₁ ∪ B12 G u₂ u₁ := by
        rw [B1_swap, B12_swap]; exact Finset.mem_union_left _ ht₁B2
      exact no_adj_D1_B1_or_B12 hV hE hℓ hn hu_ne.symm hdeg.symm (hdeg ▸ hβ) hfree hp₁' ht₁'
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end ClaimEmptySets

end Papers.arxiv_2605_03825
