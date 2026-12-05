module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine Okolie, Johannes Müller, Eno
   Akarawakc, Isaac Ajiboye, "Multi-type branching inference on contact trees with application
   to COVID-19", arXiv:2606.19405 (v1), https://arxiv.org/abs/2606.19405v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19405.Stationary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equilibrium Susceptible Depletion and Residual Reproduction Hierarchy

This module formalizes Corollary `cor:Spi-random` (lines 519–536) and the equilibrium residual
reproduction-number identity of Subsection `subsec:r0` (line 1443) of `arXiv:2606.19405v1` under
standard Lean axioms:
- closed-form telescoping sums for `∑ j, prodFactor θ r k j` and `∑ j, j * prodFactor θ r k j`;
- exact expressions for conditional and mean equilibrium-expected susceptible contacts `S_π(k)` and
  `E[S_π]`, the depletion law `E[S_π] = E[K] - 1` at `eigenCharFun W θ r = 1`, and the
  fixed-degree asymptotic limit `S_π(k) - (k - 1) → 0`;
- the strict hierarchy `R̄_0 = R_0 - β / γ < R_0` in the growing phase.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_19405

private theorem denom_pos_of_gt_neg_gamma' (θ : BranchingParams) {r : ℝ} (hr : -θ.γ < r)
    (m : ℕ) : 0 < θ.γ + (m : ℝ) * θ.β + r := by
  have hm : 0 ≤ (m : ℝ) * θ.β := mul_nonneg (Nat.cast_nonneg m) θ.β_nonneg
  linarith

private theorem denom_ne_zero_of_gt_neg_gamma' (θ : BranchingParams) {r : ℝ} (hr : -θ.γ < r)
    (m : ℕ) : θ.γ + (m : ℝ) * θ.β + r ≠ 0 :=
  ne_of_gt (denom_pos_of_gt_neg_gamma' θ hr m)

private theorem tele_term_diff (θ : BranchingParams) {r : ℝ} (hr : -θ.γ < r) {k m : ℕ}
    (hm : m < k) :
    (θ.γ + r + ((k - m : ℕ) : ℝ) * θ.β) * prodFactor θ r k m -
      (θ.γ + r + ((k - (m + 1) : ℕ) : ℝ) * θ.β) * prodFactor θ r k (m + 1) =
    (θ.γ + r) * prodFactor θ r k m := by
  have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  rw [prodFactor_step θ r k (m + 1) hm1, Nat.add_sub_cancel]
  have hsub : k - (m + 1) + 1 = k - m := by omega
  rw [hsub]
  have hd : θ.γ + ((k - (m + 1) : ℕ) : ℝ) * θ.β + r ≠ 0 :=
    denom_ne_zero_of_gt_neg_gamma' θ hr (k - (m + 1))
  have hcancel :
      (θ.γ + r + ((k - (m + 1) : ℕ) : ℝ) * θ.β) *
        (((k - m : ℕ) : ℝ) * θ.β / (θ.γ + ((k - (m + 1) : ℕ) : ℝ) * θ.β + r)) =
      ((k - m : ℕ) : ℝ) * θ.β := by
    have heq :
        θ.γ + r + ((k - (m + 1) : ℕ) : ℝ) * θ.β =
          θ.γ + ((k - (m + 1) : ℕ) : ℝ) * θ.β + r := by ring
    rw [heq, mul_div_cancel₀ _ hd]
  calc
    (θ.γ + r + ((k - m : ℕ) : ℝ) * θ.β) * prodFactor θ r k m -
        (θ.γ + r + ((k - (m + 1) : ℕ) : ℝ) * θ.β) *
          ((((k - m : ℕ) : ℝ) * θ.β / (θ.γ + ((k - (m + 1) : ℕ) : ℝ) * θ.β + r)) *
            prodFactor θ r k m)
      = (θ.γ + r + ((k - m : ℕ) : ℝ) * θ.β) * prodFactor θ r k m -
          ((θ.γ + r + ((k - (m + 1) : ℕ) : ℝ) * θ.β) *
            (((k - m : ℕ) : ℝ) * θ.β / (θ.γ + ((k - (m + 1) : ℕ) : ℝ) * θ.β + r))) *
            prodFactor θ r k m := by ring
    _ = (θ.γ + r + ((k - m : ℕ) : ℝ) * θ.β) * prodFactor θ r k m -
          (((k - m : ℕ) : ℝ) * θ.β) * prodFactor θ r k m := by rw [hcancel]
    _ = (θ.γ + r) * prodFactor θ r k m := by ring

/-- Exact telescoping identity for the normalising sum of `prodFactor` (`cor:Spi-random`). -/
theorem sum_prodFactor (θ : BranchingParams) {r : ℝ} (hr : -θ.γ < r) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), prodFactor θ r k j =
      (θ.γ + r + (k : ℝ) * θ.β) / (θ.γ + r) := by
  let T : ℕ → ℝ := fun m => (θ.γ + r + ((k - m : ℕ) : ℝ) * θ.β) * prodFactor θ r k m
  have htele : ∑ m ∈ Finset.range k, (T m - T (m + 1)) = T 0 - T k :=
    Finset.sum_range_sub' T k
  have hsum_lhs :
      ∑ m ∈ Finset.range k, (T m - T (m + 1)) =
        (θ.γ + r) * ∑ m ∈ Finset.range k, prodFactor θ r k m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => tele_term_diff θ hr (Finset.mem_range.mp hm)
  have hT0 : T 0 = θ.γ + r + (k : ℝ) * θ.β := by simp [T]
  have hTk : T k = (θ.γ + r) * prodFactor θ r k k := by simp [T]
  have hmul :
      (∑ j ∈ Finset.range (k + 1), prodFactor θ r k j) * (θ.γ + r) =
        θ.γ + r + (k : ℝ) * θ.β := by
    rw [Finset.sum_range_succ, add_mul]
    linarith
  have ha : θ.γ + r ≠ 0 := by linarith
  exact (eq_div_iff ha).mpr hmul

/-- Ground-state (`i = 0`) degree-conditional stationary frequency (`cor:Spi-random`). -/
theorem condStationary_zero (θ : BranchingParams) {r : ℝ} (hr : -θ.γ < r) (k : ℕ) :
    condStationary θ r k 0 = (θ.γ + r) / (θ.γ + r + (k : ℝ) * θ.β) := by
  rw [condStationary_def, prodFactor_zero, sum_prodFactor θ hr k, one_div, inv_div]

private theorem weighted_tele_term_diff (θ : BranchingParams) {r : ℝ} (hr : -θ.γ < r) {k m : ℕ}
    (hm : m < k) :
    (m : ℝ) * ((θ.γ + r + ((k - m : ℕ) : ℝ) * θ.β) * prodFactor θ r k m) -
      ((m + 1 : ℕ) : ℝ) *
        ((θ.γ + r + ((k - (m + 1) : ℕ) : ℝ) * θ.β) * prodFactor θ r k (m + 1)) =
    ((θ.γ + r + θ.β) * (m : ℝ) - (k : ℝ) * θ.β) * prodFactor θ r k m := by
  have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
  rw [prodFactor_step θ r k (m + 1) hm1, Nat.add_sub_cancel]
  have hsub : k - (m + 1) + 1 = k - m := by omega
  rw [hsub]
  have hd : θ.γ + ((k - (m + 1) : ℕ) : ℝ) * θ.β + r ≠ 0 :=
    denom_ne_zero_of_gt_neg_gamma' θ hr (k - (m + 1))
  have hcancel :
      (θ.γ + r + ((k - (m + 1) : ℕ) : ℝ) * θ.β) *
        (((k - m : ℕ) : ℝ) * θ.β / (θ.γ + ((k - (m + 1) : ℕ) : ℝ) * θ.β + r)) =
      ((k - m : ℕ) : ℝ) * θ.β := by
    have heq :
        θ.γ + r + ((k - (m + 1) : ℕ) : ℝ) * θ.β =
          θ.γ + ((k - (m + 1) : ℕ) : ℝ) * θ.β + r := by ring
    rw [heq, mul_div_cancel₀ _ hd]
  have hcast_km : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub (le_of_lt hm)
  calc
    (m : ℝ) * ((θ.γ + r + ((k - m : ℕ) : ℝ) * θ.β) * prodFactor θ r k m) -
        ((m + 1 : ℕ) : ℝ) *
          ((θ.γ + r + ((k - (m + 1) : ℕ) : ℝ) * θ.β) *
            ((((k - m : ℕ) : ℝ) * θ.β / (θ.γ + ((k - (m + 1) : ℕ) : ℝ) * θ.β + r)) *
              prodFactor θ r k m))
      = (m : ℝ) * ((θ.γ + r + ((k - m : ℕ) : ℝ) * θ.β) * prodFactor θ r k m) -
          ((m + 1 : ℕ) : ℝ) *
            (((θ.γ + r + ((k - (m + 1) : ℕ) : ℝ) * θ.β) *
              (((k - m : ℕ) : ℝ) * θ.β / (θ.γ + ((k - (m + 1) : ℕ) : ℝ) * θ.β + r))) *
              prodFactor θ r k m) := by ring
    _ = (m : ℝ) * ((θ.γ + r + ((k - m : ℕ) : ℝ) * θ.β) * prodFactor θ r k m) -
          ((m + 1 : ℕ) : ℝ) * ((((k - m : ℕ) : ℝ) * θ.β) * prodFactor θ r k m) := by
          rw [hcancel]
    _ = ((θ.γ + r + θ.β) * (m : ℝ) - (k : ℝ) * θ.β) * prodFactor θ r k m := by
          push_cast [hcast_km]
          ring

/-- Exact first-moment telescoping identity for `prodFactor` (`cor:Spi-random`). -/
theorem sum_mul_prodFactor (θ : BranchingParams) {r : ℝ} (hr : -θ.γ < r) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (j : ℝ) * prodFactor θ r k j =
      ((k : ℝ) * θ.β / (θ.γ + r + θ.β)) * ((θ.γ + r + (k : ℝ) * θ.β) / (θ.γ + r)) := by
  let U : ℕ → ℝ := fun m => (m : ℝ) * ((θ.γ + r + ((k - m : ℕ) : ℝ) * θ.β) * prodFactor θ r k m)
  have htele : ∑ m ∈ Finset.range k, (U m - U (m + 1)) = U 0 - U k :=
    Finset.sum_range_sub' U k
  have hU0 : U 0 = 0 := by simp [U]
  have hUk : U k = ((θ.γ + r + θ.β) * (k : ℝ) - (k : ℝ) * θ.β) * prodFactor θ r k k := by
    dsimp [U]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    ring
  have hsum_lhs :
      ∑ m ∈ Finset.range k, (U m - U (m + 1)) =
        ∑ m ∈ Finset.range k, ((θ.γ + r + θ.β) * (m : ℝ) - (k : ℝ) * θ.β) * prodFactor θ r k m :=
    Finset.sum_congr rfl fun m hm => weighted_tele_term_diff θ hr (Finset.mem_range.mp hm)
  have htot :
      ∑ j ∈ Finset.range (k + 1),
        ((θ.γ + r + θ.β) * (j : ℝ) - (k : ℝ) * θ.β) * prodFactor θ r k j = 0 := by
    rw [Finset.sum_range_succ]
    linarith
  have hlin :
      (∑ j ∈ Finset.range (k + 1), (j : ℝ) * prodFactor θ r k j) * (θ.γ + r + θ.β) =
        (k : ℝ) * θ.β * ∑ j ∈ Finset.range (k + 1), prodFactor θ r k j := by
    have hexpand :
        ∑ j ∈ Finset.range (k + 1),
          ((θ.γ + r + θ.β) * (j : ℝ) - (k : ℝ) * θ.β) * prodFactor θ r k j =
        (θ.γ + r + θ.β) * ∑ j ∈ Finset.range (k + 1), (j : ℝ) * prodFactor θ r k j -
          (k : ℝ) * θ.β * ∑ j ∈ Finset.range (k + 1), prodFactor θ r k j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hab : θ.γ + r + θ.β ≠ 0 := by linarith [θ.β_nonneg]
  rw [← sum_prodFactor θ hr k]
  exact ((eq_div_iff hab).mpr hlin).trans (mul_div_right_comm _ _ _)

/-- Closed-form conditional expected susceptible downstream neighbours `S_π(k)` at growth rate `r`
(`cor:Spi-random`). -/
theorem eqSusceptibleCond_condStationary (θ : BranchingParams) {r : ℝ} (hr : -θ.γ < r) (k : ℕ) :
    DegreeDist.eqSusceptibleCond (condStationary θ r k) k =
      (k : ℝ) * ((θ.γ + r) / (θ.γ + r + θ.β)) := by
  rw [DegreeDist.eqSusceptibleCond_def]
  have hsub :
      ∑ i ∈ Finset.range (k + 1), ((k - i : ℕ) : ℝ) * condStationary θ r k i =
        (k : ℝ) * ∑ i ∈ Finset.range (k + 1), condStationary θ r k i -
          ∑ i ∈ Finset.range (k + 1), (i : ℝ) * condStationary θ r k i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.cast_sub hik]
    ring
  rw [hsub, sum_condStationary θ hr k]
  simp_rw [condStationary_def, ← mul_div_assoc]
  rw [← Finset.sum_div, sum_mul_prodFactor θ hr k, sum_prodFactor θ hr k]
  have hden1 : θ.γ + r + (k : ℝ) * θ.β ≠ 0 := by
    linarith [mul_nonneg (Nat.cast_nonneg k) θ.β_nonneg]
  have hden2 : θ.γ + r ≠ 0 := by linarith
  have hden3 : θ.γ + r + θ.β ≠ 0 := by linarith [θ.β_nonneg]
  field_simp [hden1, hden2, hden3]
  ring

/-- Closed-form population-level expected susceptible downstream neighbours `E[S_π]`
(`cor:Spi-random`). -/
theorem meanEqSusceptible_condStationary (W : DegreeDist) (θ : BranchingParams) {r : ℝ}
    (hr : -θ.γ < r) :
    W.meanEqSusceptible (condStationary θ r) =
      W.meanDeg * ((θ.γ + r) / (θ.γ + r + θ.β)) := by
  rw [DegreeDist.meanEqSusceptible_def, DegreeDist.meanDeg_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eqSusceptibleCond_condStationary θ hr k]
  ring

/-- Identity linking the scalar eigenvalue function to the equilibrium-expected susceptible
contact count `eigenCharFun W θ r = (β / (γ + r)) * E[S_π]` (`eq:rnd-eigen-main`,
`cor:Spi-random`). -/
theorem eigenCharFun_eq_mul_meanEqSusceptible (W : DegreeDist) (θ : BranchingParams) {r : ℝ}
    (hr : -θ.γ < r) :
    eigenCharFun W θ r = (θ.β / (θ.γ + r)) * W.meanEqSusceptible (condStationary θ r) := by
  rw [eigenCharFun_eq_sum_range, DegreeDist.meanEqSusceptible_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [DegreeDist.eqSusceptibleCond_def]
  simp_rw [condStationary_def, ← mul_div_assoc]
  rw [← Finset.sum_div, sum_prodFactor θ hr k]
  have hden1 : θ.γ + r + (k : ℝ) * θ.β ≠ 0 := by
    linarith [mul_nonneg (Nat.cast_nonneg k) θ.β_nonneg]
  have hden2 : θ.γ + r ≠ 0 := by linarith
  have heq : θ.γ + (k : ℝ) * θ.β + r = θ.γ + r + (k : ℝ) * θ.β := by ring
  rw [heq]
  field_simp [hden1, hden2]

/-- Closed-form evaluation `eigenCharFun W θ r = (E[K] * β) / (γ + r + β)` for `r > -γ`. -/
theorem eigenCharFun_eq_meanDeg_mul_beta_div (W : DegreeDist) (θ : BranchingParams) {r : ℝ}
    (hr : -θ.γ < r) :
    eigenCharFun W θ r = (W.meanDeg * θ.β) / (θ.γ + r + θ.β) := by
  rw [eigenCharFun_eq_mul_meanEqSusceptible W θ hr, meanEqSusceptible_condStationary W θ hr]
  have hden1 : θ.γ + r ≠ 0 := by linarith
  have hden2 : θ.γ + r + θ.β ≠ 0 := by linarith [θ.β_nonneg]
  field_simp [hden1, hden2]

/-- Equivalence between the supercriticality condition `1 < eigenCharFun W θ 0` and
`1 + β / γ < R_0`. -/
theorem one_lt_eigenCharFun_zero_iff (W : DegreeDist) (θ : BranchingParams) :
    1 < eigenCharFun W θ 0 ↔ 1 + θ.β / θ.γ < W.basicR0 θ := by
  have h0 : -θ.γ < (0 : ℝ) := by linarith [θ.γ_pos]
  rw [eigenCharFun_eq_meanDeg_mul_beta_div W θ h0, add_zero, DegreeDist.basicR0_def]
  have hden : 0 < θ.γ + θ.β := by linarith [θ.γ_pos, θ.β_nonneg]
  rw [one_lt_div hden]
  have hmul : 1 + θ.β / θ.γ < W.meanDeg * θ.β / θ.γ ↔
      (1 + θ.β / θ.γ) * θ.γ < W.meanDeg * θ.β := by
    rw [lt_div_iff₀ θ.γ_pos]
  rw [hmul, add_mul, one_mul, div_mul_cancel₀ _ θ.γ_ne_zero]

/-- Closed-form Malthusian growth rate `r = (E[K] - 1) β - γ` at any root `eigenCharFun W θ r = 1`
with `r > -γ` (`cor:Spi-random`). -/
theorem growthRate_eq_of_eigenCharFun_eq_one (W : DegreeDist) (θ : BranchingParams) {r : ℝ}
    (hr : -θ.γ < r) (heig : eigenCharFun W θ r = 1) :
    r = (W.meanDeg - 1) * θ.β - θ.γ := by
  rw [eigenCharFun_eq_meanDeg_mul_beta_div W θ hr] at heig
  have hden2 : θ.γ + r + θ.β ≠ 0 := by linarith [θ.β_nonneg]
  have h2 : θ.γ + r + θ.β = W.meanDeg * θ.β := by
    linarith [(div_eq_iff hden2).mp heig]
  linarith

/-- Population-level depletion identity `E[S_π] = E[K] - 1` at the equilibrium growth rate
(`cor:Spi-random`). -/
theorem meanEqSusceptible_eq_meanDeg_sub_one (W : DegreeDist) (θ : BranchingParams) {r : ℝ}
    (hr : -θ.γ < r) (hβ : 0 < θ.β) (heig : eigenCharFun W θ r = 1) :
    W.meanEqSusceptible (condStationary θ r) = W.meanDeg - 1 := by
  have hr_eq : r = (W.meanDeg - 1) * θ.β - θ.γ :=
    growthRate_eq_of_eigenCharFun_eq_one W θ hr heig
  have h1 := eigenCharFun_eq_mul_meanEqSusceptible W θ hr
  rw [heig] at h1
  have hden : θ.γ + r ≠ 0 := by linarith
  have hβ_ne : θ.β ≠ 0 := ne_of_gt hβ
  have h2 : W.meanEqSusceptible (condStationary θ r) = (θ.γ + r) / θ.β := by
    have hmul : W.meanEqSusceptible (condStationary θ r) * θ.β = θ.γ + r := by
      have hdiv := div_mul_eq_mul_div θ.β (θ.γ + r) (W.meanEqSusceptible (condStationary θ r))
      rw [hdiv] at h1
      linarith [(div_eq_iff hden).mp h1.symm]
    exact (eq_div_iff hβ_ne).mpr hmul
  rw [h2, hr_eq]
  field_simp [hβ_ne]
  ring

/-- For a deterministic contact degree `k ≥ 2` (`((k : ℝ) - 1) * β - γ > -γ`), the equilibrium
expected susceptible contact count equals `k - 1` (`cor:Spi-random`). -/
theorem eqSusceptibleCond_deterministic (θ : BranchingParams) (hβ : 0 < θ.β) {k : ℕ}
    (hk : 2 ≤ k) :
    DegreeDist.eqSusceptibleCond (condStationary θ (((k : ℝ) - 1) * θ.β - θ.γ) k) k =
      (k : ℝ) - 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hr : -θ.γ < ((k : ℝ) - 1) * θ.β - θ.γ := by
    have := mul_pos hk_sub_pos hβ
    linarith
  rw [eqSusceptibleCond_condStationary θ hr k]
  have hden : (k : ℝ) * θ.β ≠ 0 := mul_ne_zero (ne_of_gt hk_pos) (ne_of_gt hβ)
  have hnum : θ.γ + (((k : ℝ) - 1) * θ.β - θ.γ) = ((k : ℝ) - 1) * θ.β := by ring
  have hden' : ((k : ℝ) - 1) * θ.β + θ.β = (k : ℝ) * θ.β := by ring
  rw [hnum, hden']
  field_simp [hden]

/-- Asymptotic depletion limit `S_π(k) - (k - 1) → 0` as `k → ∞` (`cor:Spi-random`). -/
theorem tendsto_eqSusceptibleCond_deterministic (θ : BranchingParams) (hβ : 0 < θ.β) :
    Filter.Tendsto
      (fun k : ℕ =>
        DegreeDist.eqSusceptibleCond (condStationary θ (((k : ℝ) - 1) * θ.β - θ.γ) k) k -
          ((k : ℝ) - 1))
      Filter.atTop (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  rw [eqSusceptibleCond_deterministic θ hβ hk, sub_self]

/-- Equilibrium-weighted residual reproduction number identity `R̄_0 = R_0 - β / γ` at the
stationary growth rate (`subsec:r0`, line 1443). -/
theorem eqResidualR0_condStationary (W : DegreeDist) (θ : BranchingParams) {r : ℝ}
    (hr : -θ.γ < r) (hβ : 0 < θ.β) (heig : eigenCharFun W θ r = 1) :
    W.eqResidualR0 θ (condStationary θ r) = W.basicR0 θ - θ.β / θ.γ := by
  rw [DegreeDist.eqResidualR0_eq_mul_meanEqSusceptible,
    meanEqSusceptible_eq_meanDeg_sub_one W θ hr hβ heig, DegreeDist.basicR0_def]
  ring

/-- Strict reproduction-number hierarchy `R̄_0 < R_0` in the growing phase (`subsec:r0`,
line 1443). -/
theorem eqResidualR0_condStationary_lt_basicR0 (W : DegreeDist) (θ : BranchingParams) {r : ℝ}
    (hr : -θ.γ < r) (hβ : 0 < θ.β) (heig : eigenCharFun W θ r = 1) :
    W.eqResidualR0 θ (condStationary θ r) < W.basicR0 θ := by
  rw [eqResidualR0_condStationary W θ hr hβ heig]
  have hpos : 0 < θ.β / θ.γ := div_pos hβ θ.γ_pos
  linarith

end Papers.arxiv_2606_19405
