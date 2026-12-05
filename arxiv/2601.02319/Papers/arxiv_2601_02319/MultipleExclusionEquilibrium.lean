module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumyabrata Saha, Sandeep Jangid, Thibaut
   Arnoulx de Pirey, Juliane U. Klamser, Tridib Sadhu, "A bottom-up approach to fluctuating
   hydrodynamics: Coarse-graining of stochastic lattice gases and the Dean-Kawasaki equation",
   arXiv:2601.02319 (v1), https://arxiv.org/abs/2601.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02319.LatticeExclusion
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SSMEP Local Equilibrium Averages, Non-Vacuity, and Hard-Rod Limit (`arXiv:2601.02319v1`)

This module formalizes the general-`M` equilibrium transport coefficient computation, diffusivity
derivative, joint satisfiability of the exclusion moment functional, explicit `(M + 1)`-state
stationary Markov realization of the equilibrium pair correlation, and the large-`M` Brownian
hard-rod scaling limit from Section 2.2 of Saha, Jangid, Arnoulx de Pirey, Klamser, and Sadhu
(`arXiv:2601.02319v1`).

## Main declarations

- `ssmep_eq_averages`: local-equilibrium potential `ρ / (1 - (M - 1)ρ)` and mobility
  `2ρ(1 - Mρ) / (1 - (M - 1)ρ)` for arbitrary `M ≥ 1`.
- `hasDerivAt_ssmep_meanPotential`: differentiation of `ρ / (1 - (M - 1)ρ)` yields
  `ssmepDiffusivity M ρ`.
- `ssmep_eq_averages_nonvacuous`, `ssdep_eq_averages_nonvacuous`,
  `sstep_eq_averages_nonvacuous`: joint non-vacuity and normalization `E 1 = 1` of the `M`-exclusion
  moment functional.
- `ssmep_stationaryMarkov_moments`, `ssmep_localMarkov_eq_averages`: explicit nonnegative
  stationary `(M + 1)`-state Markov measure on finite lattice windows deriving
  `⟨n_x n_{x+M}⟩ = ρ^2 / (1 - (M - 1)ρ)` and realizing local-equilibrium averages for
  `0 ≤ ρ`, `M * ρ ≤ 1`.
- `tendsto_ssmep_hardRod_limit`: large-`M` Brownian hard-rod scaling limits
  `ssmepDiffusivity M (r̃ / M) → 1 / (1 - r̃)^2` and `M * ssmepMobility M (r̃ / M) → 2 r̃`.

## Source correspondence (`manuscript.tex`, `arXiv:2601.02319v1`)

- Section 2.2: `eq:ssmep_path_int`, `eq:ssmep_fhd`, `eq:ssmep_trans_param`, pair correlation
  `<n_i n_{i+M}> = ρ^2 / (1 - (M - 1)ρ)`, and the large-`M` Brownian hard-rod limit.

## Axioms

All results are proved unconditionally using only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2601_02319

private theorem prod_Icc_sub_one_telescope' {R : Type*} [CommRing R] (f : ℕ → R) (M : ℕ) :
    1 - ∏ k ∈ Finset.Icc 1 M, (1 - f k) =
      ∑ m ∈ Finset.Icc 1 M, f m * ∏ b ∈ Finset.Icc 1 (m - 1), (1 - f b) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have htop : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [htop, Finset.prod_insert hmem, Finset.sum_insert hmem, Nat.add_sub_cancel]
    calc
      1 - (1 - f (M + 1)) * ∏ x ∈ Finset.Icc 1 M, (1 - f x)
        = (1 - ∏ x ∈ Finset.Icc 1 M, (1 - f x)) +
            f (M + 1) * ∏ x ∈ Finset.Icc 1 M, (1 - f x) := by ring
      _ = f (M + 1) * ∏ b ∈ Finset.Icc 1 M, (1 - f b) +
            ∑ m ∈ Finset.Icc 1 M, f m * ∏ b ∈ Finset.Icc 1 (m - 1), (1 - f b) := by
          rw [ih]; ring

private theorem prod_range_sub_one_telescope' {R : Type*} [CommRing R] (f : ℕ → R) (M : ℕ) :
    1 - ∏ k ∈ Finset.range M, (1 - f k) =
      ∑ k ∈ Finset.range M, f k * ∏ r ∈ Finset.range k, (1 - f r) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    calc
      1 - (∏ k ∈ Finset.range M, (1 - f k)) * (1 - f M)
        = (1 - ∏ k ∈ Finset.range M, (1 - f k)) +
            f M * ∏ r ∈ Finset.range M, (1 - f r) := by ring
      _ = (∑ k ∈ Finset.range M, f k * ∏ r ∈ Finset.range k, (1 - f r)) +
            f M * ∏ r ∈ Finset.range M, (1 - f r) := by rw [ih]

private lemma ssmep_eq_averages_window (M : ℕ) (hM : 1 ≤ M) (E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ)
    (ρ : ℝ) (i : ℤ)
    (hmean : ∀ k : ℤ, i - (M : ℤ) ≤ k → k ≤ i + (M : ℤ) → E (fun n : ℤ → ℝ ↦ n k) = ρ)
    (hexcl : ∀ a b : ℤ, i - (M : ℤ) ≤ a → a ≤ i + (M : ℤ) →
      i - (M : ℤ) ≤ b → b ≤ i + (M : ℤ) →
      1 ≤ |a - b| → |a - b| ≤ (M : ℤ) - 1 → ∀ c : (ℤ → ℝ) → ℝ,
      E (fun n : ℤ → ℝ ↦ n a * n b * c n) = 0)
    (hMpair : ∀ x : ℤ, i - (M : ℤ) ≤ x → x + (M : ℤ) ≤ i + (M : ℤ) →
      E (fun n : ℤ → ℝ ↦ n x * n (x + (M : ℤ))) = ρ ^ 2 / (1 - ((M : ℝ) - 1) * ρ))
    (hρ : 1 - ((M : ℝ) - 1) * ρ ≠ 0) :
    E (fun n : ℤ → ℝ ↦ ssmepPotential M n i) = ρ / (1 - ((M : ℝ) - 1) * ρ) ∧
      E (fun n : ℤ → ℝ ↦ ssmepRatePlus M n i + ssmepRateMinus M n i) = ssmepMobility M ρ := by
  have hprod_Icc_zero : ∀ (x : ℤ) (k : ℕ),
      i - (M : ℤ) ≤ x → x + (M : ℤ) ≤ i + (M : ℤ) → k ≤ M - 1 →
      E (fun n : ℤ → ℝ ↦ n x * n (x + (M : ℤ)) * ∏ b ∈ Finset.Icc 1 k, (1 - n (x + (b : ℤ)))) =
        ρ ^ 2 / (1 - ((M : ℝ) - 1) * ρ) := by
    intro x k hx1 hx2 hk
    have hfun : (fun n : ℤ → ℝ ↦
        n x * n (x + (M : ℤ)) * ∏ b ∈ Finset.Icc 1 k, (1 - n (x + (b : ℤ)))) =
        (fun n : ℤ → ℝ ↦ n x * n (x + (M : ℤ))) -
          ∑ b ∈ Finset.Icc 1 k, (fun n : ℤ → ℝ ↦
            n x * n (x + (b : ℤ)) *
              (n (x + (M : ℤ)) * ∏ c ∈ Finset.Icc 1 (b - 1), (1 - n (x + (c : ℤ))))) := by
      ext n
      have htn := prod_Icc_sub_one_telescope' (fun b ↦ n (x + (b : ℤ))) k
      simp only [Pi.sub_apply, Finset.sum_apply]
      calc
        n x * n (x + (M : ℤ)) * ∏ b ∈ Finset.Icc 1 k, (1 - n (x + (b : ℤ)))
          = n x * n (x + (M : ℤ)) *
              (1 - (1 - ∏ b ∈ Finset.Icc 1 k, (1 - n (x + (b : ℤ))))) := by ring
        _ = n x * n (x + (M : ℤ)) *
              (1 - ∑ b ∈ Finset.Icc 1 k,
                n (x + (b : ℤ)) * ∏ c ∈ Finset.Icc 1 (b - 1), (1 - n (x + (c : ℤ)))) := by
            rw [htn]
        _ = n x * n (x + (M : ℤ)) - ∑ b ∈ Finset.Icc 1 k,
              n x * n (x + (b : ℤ)) *
                (n (x + (M : ℤ)) * ∏ c ∈ Finset.Icc 1 (b - 1), (1 - n (x + (c : ℤ)))) := by
            rw [mul_sub, mul_one, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hfun, map_sub, map_sum, hMpair x hx1 hx2]
    have hzero : ∑ b ∈ Finset.Icc 1 k,
        E (fun n : ℤ → ℝ ↦ n x * n (x + (b : ℤ)) *
          (n (x + (M : ℤ)) * ∏ c ∈ Finset.Icc 1 (b - 1), (1 - n (x + (c : ℤ))))) = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      simp only [Finset.mem_Icc] at hb
      refine hexcl x (x + (b : ℤ)) hx1 (by omega) (by omega) (by omega) ?_ ?_ _
      · have hdiff : x - (x + (b : ℤ)) = -(b : ℤ) := by omega
        rw [hdiff, abs_neg, abs_of_nonneg (by omega)]
        omega
      · have hdiff : x - (x + (b : ℤ)) = -(b : ℤ) := by omega
        rw [hdiff, abs_neg, abs_of_nonneg (by omega)]
        omega
    rw [hzero, sub_zero]
  have hpot_m : ∀ m ∈ Finset.Icc 2 M,
      E (fun n : ℤ → ℝ ↦ ∑ a ∈ Finset.Icc 1 (m - 1),
        n (i - (a : ℤ)) * n (i - (a : ℤ) + (m : ℤ)) *
          ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i - (a : ℤ) + (b : ℤ)))) =
      if m = M then ((M : ℝ) - 1) * (ρ ^ 2 / (1 - ((M : ℝ) - 1) * ρ)) else 0 := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hsum_push : (fun n : ℤ → ℝ ↦ ∑ a ∈ Finset.Icc 1 (m - 1),
        n (i - (a : ℤ)) * n (i - (a : ℤ) + (m : ℤ)) *
          ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i - (a : ℤ) + (b : ℤ)))) =
        ∑ a ∈ Finset.Icc 1 (m - 1), (fun n : ℤ → ℝ ↦
          n (i - (a : ℤ)) * n (i - (a : ℤ) + (m : ℤ)) *
            ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i - (a : ℤ) + (b : ℤ)))) := by
      ext n; simp
    rw [hsum_push, map_sum]
    split_ifs with hmM
    · subst hmM
      have hcard : ((Finset.Icc 1 (m - 1)).card : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_sub hM, Nat.cast_one]
      calc
        ∑ a ∈ Finset.Icc 1 (m - 1),
            E (fun n : ℤ → ℝ ↦ n (i - (a : ℤ)) * n (i - (a : ℤ) + (m : ℤ)) *
              ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i - (a : ℤ) + (b : ℤ))))
          = ∑ _a ∈ Finset.Icc 1 (m - 1), (ρ ^ 2 / (1 - ((m : ℝ) - 1) * ρ)) := by
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            simp only [Finset.mem_Icc] at ha
            exact hprod_Icc_zero (i - (a : ℤ)) (m - 1) (by omega) (by omega) le_rfl
        _ = ((Finset.Icc 1 (m - 1)).card : ℝ) * (ρ ^ 2 / (1 - ((m : ℝ) - 1) * ρ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((m : ℝ) - 1) * (ρ ^ 2 / (1 - ((m : ℝ) - 1) * ρ)) := by rw [hcard]
    · refine Finset.sum_eq_zero fun a ha ↦ ?_
      simp only [Finset.mem_Icc] at ha
      refine hexcl (i - (a : ℤ)) (i - (a : ℤ) + (m : ℤ))
        (by omega) (by omega) (by omega) (by omega) ?_ ?_ _
      · have hdiff : i - (a : ℤ) - (i - (a : ℤ) + (m : ℤ)) = -(m : ℤ) := by omega
        rw [hdiff, abs_neg, abs_of_nonneg (by omega)]
        omega
      · have hdiff : i - (a : ℤ) - (i - (a : ℤ) + (m : ℤ)) = -(m : ℤ) := by omega
        rw [hdiff, abs_neg, abs_of_nonneg (by omega)]
        omega
  have hpot_val : E (fun n : ℤ → ℝ ↦ ssmepPotential M n i) = ρ / (1 - ((M : ℝ) - 1) * ρ) := by
    have hfun : (fun n : ℤ → ℝ ↦ ssmepPotential M n i) =
        (fun n : ℤ → ℝ ↦ n i) + ∑ m ∈ Finset.Icc 2 M, (fun n : ℤ → ℝ ↦
          ∑ a ∈ Finset.Icc 1 (m - 1),
            n (i - (a : ℤ)) * n (i - (a : ℤ) + (m : ℤ)) *
              ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i - (a : ℤ) + (b : ℤ)))) := by
      ext n; simp [ssmepPotential_apply]
    rw [hfun, map_add, map_sum, hmean i (by omega) (by omega)]
    have hsum_val : (∑ m ∈ Finset.Icc 2 M,
        E (fun n : ℤ → ℝ ↦ ∑ a ∈ Finset.Icc 1 (m - 1),
          n (i - (a : ℤ)) * n (i - (a : ℤ) + (m : ℤ)) *
            ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i - (a : ℤ) + (b : ℤ))))) =
        if 2 ≤ M then ((M : ℝ) - 1) * (ρ ^ 2 / (1 - ((M : ℝ) - 1) * ρ)) else 0 := by
      rw [Finset.sum_congr rfl hpot_m, Finset.sum_ite_eq']
      simp only [Finset.mem_Icc, le_rfl, and_true]
    rw [hsum_val]
    split_ifs with h2M
    · apply mul_right_cancel₀ hρ
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ hρ, div_mul_cancel₀ _ hρ]
      ring
    · have hM1 : M = 1 := by omega
      subst hM1
      simp
  have hplus_val : E (fun n : ℤ → ℝ ↦ ssmepRatePlus M n i) =
      ρ * (1 - (M : ℝ) * ρ) / (1 - ((M : ℝ) - 1) * ρ) := by
    have hfun : (fun n : ℤ → ℝ ↦ ssmepRatePlus M n i) =
        (fun n : ℤ → ℝ ↦ n i) - ∑ k ∈ Finset.Icc 1 M, (fun n : ℤ → ℝ ↦
          n i * n (i + (k : ℤ)) * ∏ b ∈ Finset.Icc 1 (k - 1), (1 - n (i + (b : ℤ)))) := by
      ext n
      have htn := prod_Icc_sub_one_telescope' (fun k ↦ n (i + (k : ℤ))) M
      simp only [ssmepRatePlus_apply, Pi.sub_apply, Finset.sum_apply]
      calc
        n i * ∏ k ∈ Finset.Icc 1 M, (1 - n (i + (k : ℤ)))
          = n i * (1 - (1 - ∏ k ∈ Finset.Icc 1 M, (1 - n (i + (k : ℤ))))) := by ring
        _ = n i * (1 - ∑ k ∈ Finset.Icc 1 M,
              n (i + (k : ℤ)) * ∏ b ∈ Finset.Icc 1 (k - 1), (1 - n (i + (b : ℤ)))) := by
            rw [htn]
        _ = n i - ∑ k ∈ Finset.Icc 1 M,
              n i * n (i + (k : ℤ)) * ∏ b ∈ Finset.Icc 1 (k - 1), (1 - n (i + (b : ℤ))) := by
            rw [mul_sub, mul_one, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun, map_sub, map_sum, hmean i (by omega) (by omega)]
    have hsplit : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem : M ∉ Finset.Icc 1 (M - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hmem, hprod_Icc_zero i (M - 1) (by omega) (by omega) le_rfl]
    have hrest : ∑ k ∈ Finset.Icc 1 (M - 1),
        E (fun n : ℤ → ℝ ↦ n i * n (i + (k : ℤ)) *
          ∏ b ∈ Finset.Icc 1 (k - 1), (1 - n (i + (b : ℤ)))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      refine hexcl i (i + (k : ℤ)) (by omega) (by omega) (by omega) (by omega) ?_ ?_ _
      · have hdiff : i - (i + (k : ℤ)) = -(k : ℤ) := by omega
        rw [hdiff, abs_neg, abs_of_nonneg (by omega)]; omega
      · have hdiff : i - (i + (k : ℤ)) = -(k : ℤ) := by omega
        rw [hdiff, abs_neg, abs_of_nonneg (by omega)]; omega
    rw [hrest, add_zero]
    apply mul_right_cancel₀ hρ
    rw [sub_mul, div_mul_cancel₀ _ hρ, div_mul_cancel₀ _ hρ]
    ring
  have hminus_val : E (fun n : ℤ → ℝ ↦ ssmepRateMinus M n i) =
      ρ * (1 - (M : ℝ) * ρ) / (1 - ((M : ℝ) - 1) * ρ) := by
    have hfun : (fun n : ℤ → ℝ ↦ ssmepRateMinus M n i) =
        (fun n : ℤ → ℝ ↦ n (i + 1)) - ∑ k ∈ Finset.range M, (fun n : ℤ → ℝ ↦
          n (i + 1) * n (i - (k : ℤ)) * ∏ r ∈ Finset.range k, (1 - n (i - (r : ℤ)))) := by
      ext n
      have htn := prod_range_sub_one_telescope' (fun k ↦ n (i - (k : ℤ))) M
      simp only [ssmepRateMinus_apply, Pi.sub_apply, Finset.sum_apply]
      calc
        n (i + 1) * ∏ k ∈ Finset.range M, (1 - n (i - (k : ℤ)))
          = n (i + 1) * (1 - (1 - ∏ k ∈ Finset.range M, (1 - n (i - (k : ℤ))))) := by ring
        _ = n (i + 1) * (1 - ∑ k ∈ Finset.range M,
              n (i - (k : ℤ)) * ∏ r ∈ Finset.range k, (1 - n (i - (r : ℤ)))) := by
            rw [htn]
        _ = n (i + 1) - ∑ k ∈ Finset.range M,
              n (i + 1) * n (i - (k : ℤ)) * ∏ r ∈ Finset.range k, (1 - n (i - (r : ℤ))) := by
            rw [mul_sub, mul_one, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfun, map_sub, map_sum, hmean (i + 1) (by omega) (by omega)]
    have hM0 : M = (M - 1) + 1 := by omega
    rw [hM0, Finset.sum_range_succ]
    have hrest : ∑ k ∈ Finset.range (M - 1),
        E (fun n : ℤ → ℝ ↦ n (i + 1) * n (i - (k : ℤ)) *
          ∏ r ∈ Finset.range k, (1 - n (i - (r : ℤ)))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_range] at hk
      refine hexcl (i + 1) (i - (k : ℤ)) (by omega) (by omega) (by omega) (by omega) ?_ ?_ _
      · have hdiff : i + 1 - (i - (k : ℤ)) = (k : ℤ) + 1 := by omega
        rw [hdiff, abs_of_nonneg (by omega)]; omega
      · have hdiff : i + 1 - (i - (k : ℤ)) = (k : ℤ) + 1 := by omega
        rw [hdiff, abs_of_nonneg (by omega)]; omega
    have htop_term : E (fun n : ℤ → ℝ ↦ n (i + 1) * n (i - ((M - 1 : ℕ) : ℤ)) *
        ∏ r ∈ Finset.range (M - 1), (1 - n (i - (r : ℤ)))) =
        ρ ^ 2 / (1 - ((M : ℝ) - 1) * ρ) := by
      have hrew : (fun n : ℤ → ℝ ↦ n (i + 1) * n (i - ((M - 1 : ℕ) : ℤ)) *
          ∏ r ∈ Finset.range (M - 1), (1 - n (i - (r : ℤ)))) =
          (fun n : ℤ → ℝ ↦
            n (i + 1 - (M : ℤ)) * n (i + 1 - (M : ℤ) + (M : ℤ)) *
              ∏ b ∈ Finset.Icc 1 (M - 1), (1 - n (i + 1 - (M : ℤ) + (b : ℤ)))) := by
        ext n
        have h1 : i - ((M - 1 : ℕ) : ℤ) = i + 1 - (M : ℤ) := by omega
        have h2 : i + 1 - (M : ℤ) + (M : ℤ) = i + 1 := by omega
        rw [h1, h2, mul_comm (n (i + 1)) (n (i + 1 - (M : ℤ)))]
        congr 1
        refine Finset.prod_nbij (fun r ↦ M - 1 - r) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢
          omega
        · intro r₁ hr₁ r₂ hr₂ h
          simp only [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
          dsimp only at h
          omega
        · intro b hb
          simp only [Finset.mem_coe, Finset.mem_Icc] at hb
          exact ⟨M - 1 - b, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro r hr
          simp only [Finset.mem_range] at hr
          congr 2; omega
      rw [hrew]
      exact hprod_Icc_zero (i + 1 - (M : ℤ)) (M - 1) (by omega) (by omega) le_rfl
    rw [hrest, zero_add, htop_term, ← hM0]
    apply mul_right_cancel₀ hρ
    rw [sub_mul, div_mul_cancel₀ _ hρ, div_mul_cancel₀ _ hρ]
    ring
  refine ⟨hpot_val, ?_⟩
  have hsum_fn : (fun n : ℤ → ℝ ↦ ssmepRatePlus M n i + ssmepRateMinus M n i) =
      (fun n : ℤ → ℝ ↦ ssmepRatePlus M n i) + (fun n : ℤ → ℝ ↦ ssmepRateMinus M n i) := rfl
  rw [hsum_fn, map_add, hplus_val, hminus_val, ssmepMobility_apply]
  ring

/-- Local-equilibrium transport averages for general SSMEP of range `M ≥ 1`. -/
theorem ssmep_eq_averages (M : ℕ) (hM : 1 ≤ M) (E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ) (ρ : ℝ) (i : ℤ)
    (hmean : ∀ k : ℤ, E (fun n : ℤ → ℝ ↦ n k) = ρ)
    (hexcl : ∀ a b : ℤ, 1 ≤ |a - b| → |a - b| ≤ (M : ℤ) - 1 → ∀ c : (ℤ → ℝ) → ℝ,
      E (fun n : ℤ → ℝ ↦ n a * n b * c n) = 0)
    (hMpair : ∀ x : ℤ, E (fun n : ℤ → ℝ ↦ n x * n (x + (M : ℤ))) =
      ρ ^ 2 / (1 - ((M : ℝ) - 1) * ρ))
    (hρ : 1 - ((M : ℝ) - 1) * ρ ≠ 0) :
    E (fun n : ℤ → ℝ ↦ ssmepPotential M n i) = ρ / (1 - ((M : ℝ) - 1) * ρ) ∧
      E (fun n : ℤ → ℝ ↦ ssmepRatePlus M n i + ssmepRateMinus M n i) = ssmepMobility M ρ :=
  ssmep_eq_averages_window M hM E ρ i (fun k _ _ ↦ hmean k)
    (fun a b _ _ _ _ hab1 hab2 c ↦ hexcl a b hab1 hab2 c) (fun x _ _ ↦ hMpair x) hρ

/-- Derivative of the mean SSMEP potential `ρ ↦ ρ / [1 - (M - 1)ρ]` equals
`ssmepDiffusivity M ρ`. -/
theorem hasDerivAt_ssmep_meanPotential (M : ℕ) {ρ : ℝ} (hρ : 1 - ((M : ℝ) - 1) * ρ ≠ 0) :
    HasDerivAt (fun r ↦ r / (1 - ((M : ℝ) - 1) * r)) (ssmepDiffusivity M ρ) ρ := by
  have hd := (hasDerivAt_id ρ).div
    (((hasDerivAt_id ρ).const_mul ((M : ℝ) - 1)).const_sub 1) hρ
  refine hd.congr_deriv ?_
  rw [ssmepDiffusivity_apply]
  simp only [id_eq]
  apply mul_right_cancel₀ (pow_ne_zero 2 hρ)
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hρ), div_mul_cancel₀ _ (pow_ne_zero 2 hρ)]
  ring

private def IsAdmissibleExclConfig (M : ℕ) (n : ℤ → ℝ) : Prop :=
  (∀ k : ℤ, n k = 0 ∨ n k = 1) ∧
    ∀ a b : ℤ, 1 ≤ |a - b| → |a - b| ≤ (M : ℤ) - 1 → n a * n b = 0

private def singleParticleConfig (u : ℤ) : ℤ → ℝ :=
  fun k ↦ if k = u then 1 else 0

private def pairParticleConfig (M : ℕ) (y : ℤ) : ℤ → ℝ :=
  fun k ↦ if k = y ∨ k = y + (M : ℤ) then 1 else 0

private theorem emptyConfig_admissible (M : ℕ) :
    IsAdmissibleExclConfig M (fun _ ↦ 0) :=
  ⟨fun _ ↦ Or.inl rfl, fun _ _ _ _ ↦ zero_mul 0⟩

private theorem singleParticleConfig_admissible (M : ℕ) (u : ℤ) :
    IsAdmissibleExclConfig M (singleParticleConfig u) := by
  refine ⟨fun k ↦ ?_, fun a b hab _ ↦ ?_⟩
  · dsimp [singleParticleConfig]; split_ifs <;> simp
  · dsimp [singleParticleConfig]
    split_ifs with ha hb
    · subst ha hb; simp at hab
    · simp
    · simp
    · simp

private theorem pairParticleConfig_admissible {M : ℕ} (hM : 1 ≤ M) (y : ℤ) :
    IsAdmissibleExclConfig M (pairParticleConfig M y) := by
  refine ⟨fun k ↦ ?_, fun a b hab1 hab2 ↦ ?_⟩
  · dsimp [pairParticleConfig]; split_ifs <;> simp
  · dsimp [pairParticleConfig]
    split_ifs with ha hb
    · exfalso
      rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
      · rw [ha0, hb0] at hab1; simp at hab1
      · rw [ha0, hb1] at hab2
        have hdiff : y - (y + (M : ℤ)) = -(M : ℤ) := by omega
        rw [hdiff, abs_neg, abs_of_nonneg (by omega)] at hab2; omega
      · rw [ha1, hb0] at hab2
        have hdiff : y + (M : ℤ) - y = (M : ℤ) := by omega
        rw [hdiff, abs_of_nonneg (by omega)] at hab2; omega
      · rw [ha1, hb1] at hab1; simp at hab1
    · simp
    · simp
    · simp

/-- Explicit non-vacuity and normalization of `ssmep_eq_averages`: for every `M ≥ 1` and every
`ρ : ℝ` with `1 - (M - 1)ρ ≠ 0` (in particular for all physical densities `0 ≤ ρ` with `M * ρ < 1`),
there exists a normalized `ℝ`-linear functional `E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ` with `E 1 = 1`
satisfying all `M`-exclusion moment equations simultaneously together with the resulting transport
averages. -/
theorem ssmep_eq_averages_nonvacuous (M : ℕ) (hM : 1 ≤ M) (ρ : ℝ)
    (hρ : 1 - ((M : ℝ) - 1) * ρ ≠ 0) :
    ∃ E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ,
      E (fun _ ↦ 1) = 1 ∧
      (∀ k : ℤ, E (fun n : ℤ → ℝ ↦ n k) = ρ) ∧
      (∀ a b : ℤ, 1 ≤ |a - b| → |a - b| ≤ (M : ℤ) - 1 → ∀ c : (ℤ → ℝ) → ℝ,
        E (fun n : ℤ → ℝ ↦ n a * n b * c n) = 0) ∧
      (∀ x : ℤ, E (fun n : ℤ → ℝ ↦ n x * n (x + (M : ℤ))) =
        ρ ^ 2 / (1 - ((M : ℝ) - 1) * ρ)) ∧
      (∀ i : ℤ, E (fun n : ℤ → ℝ ↦ ssmepPotential M n i) = ρ / (1 - ((M : ℝ) - 1) * ρ) ∧
        E (fun n : ℤ → ℝ ↦ ssmepRatePlus M n i + ssmepRateMinus M n i) =
          ssmepMobility M ρ) := by
  let Z : Submodule ℝ ((ℤ → ℝ) → ℝ) :=
    { carrier := { f : (ℤ → ℝ) → ℝ | ∀ n : ℤ → ℝ, IsAdmissibleExclConfig M n → f n = 0 }
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hf hg n hn ↦ by simp [hf n hn, hg n hn]
      smul_mem' := fun r f hf n hn ↦ by simp [hf n hn] }
  let g : Option (ℤ ⊕ ℤ) → ((ℤ → ℝ) → ℝ) :=
    Option.elim' (fun _ ↦ 1)
      (Sum.elim (fun k (n : ℤ → ℝ) ↦ n k) (fun x (n : ℤ → ℝ) ↦ n x * n (x + (M : ℤ))))
  let w : Option (ℤ ⊕ ℤ) → ℝ :=
    Option.elim' 1 (Sum.elim (fun _ ↦ ρ) (fun _ ↦ ρ ^ 2 / (1 - ((M : ℝ) - 1) * ρ)))
  let q : Option (ℤ ⊕ ℤ) → ((ℤ → ℝ) → ℝ) ⧸ Z := fun idx ↦ Z.mkQ (g idx)
  have hlin : LinearIndependent ℝ q := by
    rw [linearIndependent_iff']
    intro s c hc
    have hmemZ : (∑ idx ∈ s, c idx • g idx) ∈ Z := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change Z.mkQ (∑ idx ∈ s, c idx • g idx) = 0
      rw [map_sum]
      simpa only [map_smul] using hc
    have hnone : none ∈ s → c none = 0 := by
      intro h0_mem
      have h0 := hmemZ (fun _ ↦ 0) (emptyConfig_admissible M)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      rw [Finset.sum_eq_single none] at h0
      · simpa [g] using h0
      · intro idx _ hne
        rcases idx with _ | idx
        · exact absurd rfl hne
        · rcases idx with k | x <;> simp [g]
      · intro hnot; exact absurd h0_mem hnot
    have hα : ∀ u : ℤ, some (Sum.inl u) ∈ s → c (some (Sum.inl u)) = 0 := by
      intro u hu
      have h0 := hmemZ (singleParticleConfig u) (singleParticleConfig_admissible M u)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      rw [Finset.sum_eq_single (some (Sum.inl u))] at h0
      · simpa [g, singleParticleConfig] using h0
      · intro idx hidx_in hne
        rcases idx with _ | idx
        · simp [hnone hidx_in]
        · rcases idx with k | x
          · have hku : k ≠ u := fun h ↦ hne (congrArg (fun z ↦ some (Sum.inl z)) h)
            simp [g, singleParticleConfig, hku]
          · dsimp [g, singleParticleConfig]
            split_ifs with hx1 hx2
            · omega
            · simp
            · simp
            · simp
      · intro hnot; exact absurd hu hnot
    have hβ : ∀ y : ℤ, some (Sum.inr y) ∈ s → c (some (Sum.inr y)) = 0 := by
      intro y hy
      have h0 := hmemZ (pairParticleConfig M y) (pairParticleConfig_admissible hM y)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      rw [Finset.sum_eq_single (some (Sum.inr y))] at h0
      · simpa [g, pairParticleConfig] using h0
      · intro idx hidx_in hne
        rcases idx with _ | idx
        · simp [hnone hidx_in]
        · rcases idx with k | x
          · simp [hα k hidx_in]
          · dsimp [g, pairParticleConfig]
            split_ifs with hx1 hx2
            · exfalso
              have hMZ : (1 : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr hM
              rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
              · omega
              · exact hne (congrArg (fun z ↦ some (Sum.inr z)) (by omega))
              · omega
              · omega
            · simp
            · simp
            · simp
      · intro hnot; exact absurd hy hnot
    intro idx hidx
    rcases idx with _ | idx
    · exact hnone hidx
    · rcases idx with u | y
      · exact hα u hidx
      · exact hβ y hidx
  let Lq := Finsupp.linearCombination ℝ q
  let Lw := Finsupp.linearCombination ℝ w
  have hinj : Function.Injective Lq := hlin
  let e := LinearEquiv.ofInjective Lq hinj
  let φ₀ : LinearMap.range Lq →ₗ[ℝ] ℝ := Lw.comp e.symm.toLinearMap
  obtain ⟨φ, hφ⟩ := φ₀.exists_extend
  have hval : ∀ idx : Option (ℤ ⊕ ℤ), φ (q idx) = w idx := by
    intro idx
    have hmem : q idx ∈ LinearMap.range Lq := ⟨Finsupp.single idx 1, by simp [Lq]⟩
    change φ ((LinearMap.range Lq).subtype ⟨q idx, hmem⟩) = w idx
    rw [← LinearMap.comp_apply, hφ]
    have heq : e (Finsupp.single idx 1) = ⟨q idx, hmem⟩ := by
      apply Subtype.ext
      simp [e, Lq]
    simp [φ₀, ← heq, Lw]
  let E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ := φ.comp Z.mkQ
  have h1 : E (fun _ ↦ 1) = 1 := by simpa [E, q, g, w] using hval none
  have hm : ∀ k : ℤ, E (fun n : ℤ → ℝ ↦ n k) = ρ := fun k ↦ by
    simpa [E, q, g, w] using hval (some (Sum.inl k))
  have hx : ∀ a b : ℤ, 1 ≤ |a - b| → |a - b| ≤ (M : ℤ) - 1 → ∀ c : (ℤ → ℝ) → ℝ,
      E (fun n : ℤ → ℝ ↦ n a * n b * c n) = 0 := by
    intro a b hab1 hab2 c
    have hfZ : (fun n : ℤ → ℝ ↦ n a * n b * c n) ∈ Z := by
      intro n hn
      dsimp only
      rw [hn.2 a b hab1 hab2, zero_mul]
    have hq0 : Z.mkQ (fun n : ℤ → ℝ ↦ n a * n b * c n) = 0 :=
      (Submodule.Quotient.mk_eq_zero Z).mpr hfZ
    simp [E, hq0]
  have hp : ∀ x : ℤ, E (fun n : ℤ → ℝ ↦ n x * n (x + (M : ℤ))) =
      ρ ^ 2 / (1 - ((M : ℝ) - 1) * ρ) := fun x ↦ by
    simpa [E, q, g, w] using hval (some (Sum.inr x))
  refine ⟨E, h1, hm, hx, hp, fun i ↦ ssmep_eq_averages M hM E ρ i hm hx hp hρ⟩

/-- Non-vacuity of the SSDEP (`M = 2`) hypotheses in `ssdep_eq_averages` for any `ρ ≠ 1`. -/
theorem ssdep_eq_averages_nonvacuous {ρ : ℝ} (hρ : ρ ≠ 1) :
    ∃ E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ,
      E (fun _ ↦ 1) = 1 ∧
      (∀ k : ℤ, E (fun n : ℤ → ℝ ↦ n k) = ρ) ∧
      (∀ (j : ℤ) (c : (ℤ → ℝ) → ℝ), E (fun n : ℤ → ℝ ↦ n j * n (j + 1) * c n) = 0) ∧
      (∀ j : ℤ, E (fun n : ℤ → ℝ ↦ n j * n (j + 2)) = ρ ^ 2 / (1 - ρ)) ∧
      (∀ i : ℤ, E (fun n : ℤ → ℝ ↦ ssdepPotential n i) = ρ / (1 - ρ) ∧
        E (fun n : ℤ → ℝ ↦ ssdepRatePlus n i + ssdepRateMinus n i) = ssdepMobility ρ) := by
  have h1ρ : 1 - (((2 : ℕ) : ℝ) - 1) * ρ ≠ 0 := by
    have : 1 - (((2 : ℕ) : ℝ) - 1) * ρ = 1 - ρ := by norm_num
    rw [this]
    exact sub_ne_zero.mpr hρ.symm
  obtain ⟨E, h1, hm, hx, hp, _⟩ := ssmep_eq_averages_nonvacuous 2 (by omega) ρ h1ρ
  have hx' : ∀ (j : ℤ) (c : (ℤ → ℝ) → ℝ), E (fun n : ℤ → ℝ ↦ n j * n (j + 1) * c n) = 0 := by
    intro j c
    have hdiff : j - (j + 1) = -1 := by omega
    refine hx j (j + 1) ?_ ?_ c
    · rw [hdiff]; decide
    · rw [hdiff]; decide
  have hp' : ∀ j : ℤ, E (fun n : ℤ → ℝ ↦ n j * n (j + 2)) = ρ ^ 2 / (1 - ρ) := by
    intro j
    have h := hp j
    norm_num at h
    exact h
  exact ⟨E, h1, hm, hx', hp', fun i ↦ ssdep_eq_averages E ρ i hm hx' hp' hρ⟩

/-- Non-vacuity of the SSTEP (`M = 3`) hypotheses in `sstep_eq_averages` for any `1 - 2ρ ≠ 0`. -/
theorem sstep_eq_averages_nonvacuous {ρ : ℝ} (hρ : 1 - 2 * ρ ≠ 0) :
    ∃ E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ,
      E (fun _ ↦ 1) = 1 ∧
      (∀ k : ℤ, E (fun n : ℤ → ℝ ↦ n k) = ρ) ∧
      (∀ (j d : ℤ), 1 ≤ d → d ≤ 2 → ∀ (c : (ℤ → ℝ) → ℝ),
        E (fun n : ℤ → ℝ ↦ n j * n (j + d) * c n) = 0) ∧
      (∀ j : ℤ, E (fun n : ℤ → ℝ ↦ n j * n (j + 3)) = ρ ^ 2 / (1 - 2 * ρ)) ∧
      (∀ i : ℤ, E (fun n : ℤ → ℝ ↦ sstepPotential n i) = ρ / (1 - 2 * ρ) ∧
        E (fun n : ℤ → ℝ ↦ sstepRatePlus n i + sstepRateMinus n i) = sstepMobility ρ) := by
  have h1ρ : 1 - (((3 : ℕ) : ℝ) - 1) * ρ ≠ 0 := by
    have : 1 - (((3 : ℕ) : ℝ) - 1) * ρ = 1 - 2 * ρ := by norm_num
    rw [this]
    exact hρ
  obtain ⟨E, h1, hm, hx, hp, _⟩ := ssmep_eq_averages_nonvacuous 3 (by omega) ρ h1ρ
  have hx' : ∀ (j d : ℤ), 1 ≤ d → d ≤ 2 → ∀ (c : (ℤ → ℝ) → ℝ),
      E (fun n : ℤ → ℝ ↦ n j * n (j + d) * c n) = 0 := by
    intro j d hd1 hd2 c
    have hdiff : j - (j + d) = -d := by omega
    refine hx j (j + d) ?_ ?_ c
    · rw [hdiff, abs_neg, abs_of_nonneg (by omega)]; exact hd1
    · rw [hdiff, abs_neg, abs_of_nonneg (by omega)]; omega
  have hp' : ∀ j : ℤ, E (fun n : ℤ → ℝ ↦ n j * n (j + 3)) = ρ ^ 2 / (1 - 2 * ρ) := by
    intro j
    have h := hp j
    norm_num at h
    exact h
  exact ⟨E, h1, hm, hx', hp', fun i ↦ sstep_eq_averages E ρ i hm hx' hp' hρ⟩

/-! ### 4. Stationary `(M + 1)`-State Markov Chain Realization -/

private def mkOcc {M : ℕ} (s : Fin (M + 1)) : ℝ :=
  if s.val = 0 then 1 else 0

private def mkStat (M : ℕ) (ρ : ℝ) (s : Fin (M + 1)) : ℝ :=
  if s.val < M then ρ else 1 - (M : ℝ) * ρ

private def mkTrans (M : ℕ) (ρ : ℝ) (s t : Fin (M + 1)) : ℝ :=
  let den := 1 - ((M : ℝ) - 1) * ρ
  if s.val + 1 < M then (if t.val = s.val + 1 then 1 else 0)
  else (if t.val = 0 then ρ / den else if t.val = M then (1 - (M : ℝ) * ρ) / den else 0)

private def pathWeight (M L : ℕ) (ρ : ℝ) (ω : Fin (L + 1) → Fin (M + 1)) : ℝ :=
  mkStat M ρ (ω 0) * ∏ k : Fin L, mkTrans M ρ (ω k.castSucc) (ω k.succ)

private lemma ssmep_den_pos {M : ℕ} (hM : 1 ≤ M) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hMρ : (M : ℝ) * ρ ≤ 1) :
    0 < 1 - ((M : ℝ) - 1) * ρ := by
  rcases eq_or_lt_of_le hM with rfl | hM2
  · simp
  · have hM2' : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    nlinarith

private lemma mkStat_nonneg {M : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hMρ : (M : ℝ) * ρ ≤ 1)
    (s : Fin (M + 1)) : 0 ≤ mkStat M ρ s := by
  dsimp [mkStat]
  split_ifs <;> linarith

private lemma sum_mkStat (M : ℕ) (ρ : ℝ) :
    ∑ s : Fin (M + 1), mkStat M ρ s = 1 := by
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ s : Fin M, mkStat M ρ s.castSucc = ρ := fun s ↦ by
    simp [mkStat, s.isLt]
  have hlast : mkStat M ρ (Fin.last M) = 1 - (M : ℝ) * ρ := by
    simp [mkStat]
  simp only [hcast, hlast, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private lemma mkTrans_nonneg {M : ℕ} (hM : 1 ≤ M) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hMρ : (M : ℝ) * ρ ≤ 1) (s t : Fin (M + 1)) : 0 ≤ mkTrans M ρ s t := by
  have hden := ssmep_den_pos hM hρ0 hMρ
  dsimp [mkTrans]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg hρ0 hden.le
  · exact div_nonneg (sub_nonneg.mpr hMρ) hden.le
  · exact le_rfl

private lemma sum_mkTrans {M : ℕ} (hM : 1 ≤ M) {ρ : ℝ} (hden : 1 - ((M : ℝ) - 1) * ρ ≠ 0)
    (s : Fin (M + 1)) :
    ∑ t : Fin (M + 1), mkTrans M ρ s t = 1 := by
  by_cases hs : s.val + 1 < M
  · let t₀ : Fin (M + 1) := ⟨s.val + 1, by omega⟩
    have hfun : ∀ t : Fin (M + 1), mkTrans M ρ s t = if t = t₀ then 1 else 0 := fun t ↦ by
      simp [mkTrans, hs, Fin.ext_iff, t₀]
    simp_rw [hfun]
    simp
  · let t0 : Fin (M + 1) := 0
    let tM : Fin (M + 1) := Fin.last M
    have hne : t0 ≠ tM := by
      intro h
      have hv := congrArg Fin.val h
      simp only [t0, Fin.val_zero, tM, Fin.val_last] at hv
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ tM⟩)]
    have hrest : ∑ t ∈ (Finset.univ.erase t0).erase tM, mkTrans M ρ s t = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at ht
      have htM : t.val ≠ M := fun h ↦ ht.1 (Fin.ext (by simpa [tM] using h))
      have ht0 : t.val ≠ 0 := fun h ↦ ht.2.1 (Fin.ext (by simpa [t0] using h))
      simp [mkTrans, hs, ht0, htM]
    have h0val : mkTrans M ρ s t0 = ρ / (1 - ((M : ℝ) - 1) * ρ) := by
      simp [mkTrans, hs, t0]
    have hMval : mkTrans M ρ s tM = (1 - (M : ℝ) * ρ) / (1 - ((M : ℝ) - 1) * ρ) := by
      have hM0 : M ≠ 0 := by omega
      simp [mkTrans, hs, tM, hM0]
    rw [hrest, add_zero, h0val, hMval, ← add_div,
      show ρ + (1 - (M : ℝ) * ρ) = 1 - ((M : ℝ) - 1) * ρ by ring, div_self hden]

private lemma mkStat_stationary {M : ℕ} (hM : 1 ≤ M) {ρ : ℝ}
    (hden : 1 - ((M : ℝ) - 1) * ρ ≠ 0) (t : Fin (M + 1)) :
    ∑ s : Fin (M + 1), mkStat M ρ s * mkTrans M ρ s t = mkStat M ρ t := by
  let s₁ : Fin (M + 1) := ⟨M - 1, by omega⟩
  let s₂ : Fin (M + 1) := Fin.last M
  have hsne : s₁ ≠ s₂ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [s₁, Fin.val_last, s₂] at hv
    omega
  have hs12 : mkStat M ρ s₁ + mkStat M ρ s₂ = 1 - ((M : ℝ) - 1) * ρ := by
    rcases eq_or_lt_of_le hM with rfl | hM2
    · simp [mkStat, s₁, s₂]
    · have h1lt : M - 1 < M := by omega
      simp only [mkStat, s₁, h1lt, ↓reduceIte, s₂, Fin.val_last, lt_self_iff_false]
      ring
  by_cases ht0 : t.val = 0
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsne.symm, Finset.mem_univ s₂⟩)]
    have hrest : ∑ s ∈ (Finset.univ.erase s₁).erase s₂, mkStat M ρ s * mkTrans M ρ s t = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hs
      have hns2 : s.val ≠ M := fun h ↦ hs.1 (Fin.ext (by simpa [s₂] using h))
      have hns1 : s.val ≠ M - 1 := fun h ↦ hs.2.1 (Fin.ext (by simpa [s₁] using h))
      have hslt : s.val + 1 < M := by omega
      simp [mkTrans, hslt, ht0]
    have hv1 : mkTrans M ρ s₁ t = ρ / (1 - ((M : ℝ) - 1) * ρ) := by
      have hns1 : ¬ s₁.val + 1 < M := by simp [s₁]; omega
      simp [mkTrans, hns1, ht0]
    have hv2 : mkTrans M ρ s₂ t = ρ / (1 - ((M : ℝ) - 1) * ρ) := by
      have hns2 : ¬ s₂.val + 1 < M := by simp [s₂]
      simp [mkTrans, hns2, ht0]
    have hst : mkStat M ρ t = ρ := by
      dsimp [mkStat]
      split_ifs <;> [rfl; omega]
    rw [hrest, add_zero, hv1, hv2, hst, ← add_mul, hs12]
    field_simp [hden]
  · by_cases htM : t.val < M
    · let s₀ : Fin (M + 1) := ⟨t.val - 1, by omega⟩
      have hsum : ∑ s : Fin (M + 1), mkStat M ρ s * mkTrans M ρ s t =
          mkStat M ρ s₀ * mkTrans M ρ s₀ t := by
        refine Finset.sum_eq_single s₀ (fun s _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ s₀) h)
        by_cases hslt : s.val + 1 < M
        · have hne' : t.val ≠ s.val + 1 := fun heq ↦ hne (Fin.ext (by simp [s₀]; omega))
          simp [mkTrans, hslt, hne']
        · have hntM : t.val ≠ M := by omega
          simp [mkTrans, hslt, ht0, hntM]
      have hs0lt : s₀.val + 1 < M := by simp [s₀]; omega
      have hs0eq : t.val = s₀.val + 1 := by simp [s₀]; omega
      have hstat0 : mkStat M ρ s₀ = ρ := by simp [mkStat, s₀]; omega
      have hstatt : mkStat M ρ t = ρ := by simp [mkStat, htM]
      rw [hsum, show mkTrans M ρ s₀ t = 1 by simp [mkTrans, hs0lt, hs0eq], mul_one, hstat0, hstatt]
    · have htMeq : t.val = M := by omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsne.symm, Finset.mem_univ s₂⟩)]
      have hrest :
          ∑ s ∈ (Finset.univ.erase s₁).erase s₂, mkStat M ρ s * mkTrans M ρ s t = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hs
        have hns2 : s.val ≠ M := fun h ↦ hs.1 (Fin.ext (by simpa [s₂] using h))
        have hns1 : s.val ≠ M - 1 := fun h ↦ hs.2.1 (Fin.ext (by simpa [s₁] using h))
        have hslt : s.val + 1 < M := by omega
        have hne : t.val ≠ s.val + 1 := by omega
        simp [mkTrans, hslt, hne]
      have hv1 : mkTrans M ρ s₁ t = (1 - (M : ℝ) * ρ) / (1 - ((M : ℝ) - 1) * ρ) := by
        dsimp [mkTrans, s₁]
        split_ifs <;> first | rfl | omega
      have hv2 : mkTrans M ρ s₂ t = (1 - (M : ℝ) * ρ) / (1 - ((M : ℝ) - 1) * ρ) := by
        dsimp [mkTrans, s₂]
        split_ifs <;> first | rfl | omega
      have hst : mkStat M ρ t = 1 - (M : ℝ) * ρ := by simp [mkStat, htMeq]
      rw [hrest, add_zero, hv1, hv2, hst, ← add_mul, hs12]
      field_simp [hden]

private def snocPathEquiv (L M : ℕ) :
    (Fin (L + 1) → Fin (M + 1)) × Fin (M + 1) ≃ (Fin (L + 2) → Fin (M + 1)) where
  toFun p := Fin.snoc p.1 p.2
  invFun ω := (Fin.init ω, ω (Fin.last (L + 1)))
  left_inv p := by rcases p with ⟨p₁, p₂⟩; exact Prod.ext (by simp) (by simp)
  right_inv ω := Fin.snoc_init_self ω

private def consPathEquiv (L M : ℕ) :
    Fin (M + 1) × (Fin (L + 1) → Fin (M + 1)) ≃ (Fin (L + 2) → Fin (M + 1)) where
  toFun p := Fin.cons p.1 p.2
  invFun ω := (ω 0, Fin.tail ω)
  left_inv p := by rcases p with ⟨p₁, p₂⟩; exact Prod.ext rfl (by simp)
  right_inv ω := Fin.cons_self_tail ω

private lemma pathWeight_snoc (M L : ℕ) (ρ : ℝ) (p : Fin (L + 1) → Fin (M + 1))
    (t : Fin (M + 1)) :
    pathWeight M (L + 1) ρ (Fin.snoc p t) =
      pathWeight M L ρ p * mkTrans M ρ (p (Fin.last L)) t := by
  unfold pathWeight
  have h0 : Fin.snoc (α := fun _ ↦ Fin (M + 1)) p t 0 = p 0 := by
    change Fin.snoc (α := fun _ ↦ Fin (M + 1)) p t (0 : Fin (L + 1)).castSucc = p 0
    exact @Fin.snoc_castSucc (L + 1) (fun _ ↦ Fin (M + 1)) t p 0
  rw [h0, Fin.prod_univ_castSucc]
  have hprod : ∏ k : Fin L, mkTrans M ρ
        (Fin.snoc (α := fun _ ↦ Fin (M + 1)) p t k.castSucc.castSucc)
        (Fin.snoc (α := fun _ ↦ Fin (M + 1)) p t k.castSucc.succ) =
      ∏ k : Fin L, mkTrans M ρ (p k.castSucc) (p k.succ) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Fin.castSucc_succ,
      @Fin.snoc_castSucc (L + 1) (fun _ ↦ Fin (M + 1)) t p k.castSucc,
      @Fin.snoc_castSucc (L + 1) (fun _ ↦ Fin (M + 1)) t p k.succ]
  have hlast1 : Fin.snoc (α := fun _ ↦ Fin (M + 1)) p t (Fin.last L).castSucc = p (Fin.last L) :=
    @Fin.snoc_castSucc (L + 1) (fun _ ↦ Fin (M + 1)) t p (Fin.last L)
  have hlast2 : Fin.snoc (α := fun _ ↦ Fin (M + 1)) p t (Fin.last L).succ = t := by
    rw [Fin.succ_last]
    exact @Fin.snoc_last (L + 1) (fun _ ↦ Fin (M + 1)) t p
  rw [hprod, hlast1, hlast2]
  ring

private lemma pathWeight_cons (M L : ℕ) (ρ : ℝ) (s : Fin (M + 1))
    (p : Fin (L + 1) → Fin (M + 1)) :
    pathWeight M (L + 1) ρ (Fin.cons s p) =
      mkStat M ρ s * mkTrans M ρ s (p 0) *
        ∏ k : Fin L, mkTrans M ρ (p k.castSucc) (p k.succ) := by
  unfold pathWeight
  rw [@Fin.cons_zero (L + 1) (fun _ ↦ Fin (M + 1)) s p, Fin.prod_univ_succ]
  have h01 : Fin.cons (α := fun _ ↦ Fin (M + 1)) s p (0 : Fin (L + 1)).castSucc = s := by
    rw [Fin.castSucc_zero]
    exact @Fin.cons_zero (L + 1) (fun _ ↦ Fin (M + 1)) s p
  have h02 : Fin.cons (α := fun _ ↦ Fin (M + 1)) s p (0 : Fin (L + 1)).succ = p 0 :=
    @Fin.cons_succ (L + 1) (fun _ ↦ Fin (M + 1)) s p 0
  have hprod : ∏ k : Fin L, mkTrans M ρ
        (Fin.cons (α := fun _ ↦ Fin (M + 1)) s p k.succ.castSucc)
        (Fin.cons (α := fun _ ↦ Fin (M + 1)) s p k.succ.succ) =
      ∏ k : Fin L, mkTrans M ρ (p k.castSucc) (p k.succ) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Fin.castSucc_succ,
      @Fin.cons_succ (L + 1) (fun _ ↦ Fin (M + 1)) s p k.castSucc,
      @Fin.cons_succ (L + 1) (fun _ ↦ Fin (M + 1)) s p k.succ]
  rw [h01, h02, hprod]
  ring

private lemma sum_pathWeight_snoc {M L : ℕ} (hM : 1 ≤ M) {ρ : ℝ}
    (hden : 1 - ((M : ℝ) - 1) * ρ ≠ 0) (f : (Fin (L + 1) → Fin (M + 1)) → ℝ) :
    ∑ ω : Fin (L + 2) → Fin (M + 1), pathWeight M (L + 1) ρ ω * f (Fin.init ω) =
      ∑ ω : Fin (L + 1) → Fin (M + 1), pathWeight M L ρ ω * f ω := by
  rw [← Fintype.sum_equiv (snocPathEquiv L M)
    (fun p ↦ pathWeight M (L + 1) ρ (Fin.snoc p.1 p.2) * f p.1)
    (fun ω ↦ pathWeight M (L + 1) ρ ω * f (Fin.init ω))
    (fun p ↦ by rcases p with ⟨p₁, p₂⟩; simp [snocPathEquiv])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  calc
    ∑ t : Fin (M + 1), pathWeight M (L + 1) ρ (Fin.snoc p t) * f p
      = (pathWeight M L ρ p * f p) * ∑ t : Fin (M + 1), mkTrans M ρ (p (Fin.last L)) t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pathWeight_snoc]
        ring
    _ = pathWeight M L ρ p * f p := by rw [sum_mkTrans hM hden, mul_one]

private lemma sum_pathWeight_cons {M L : ℕ} (hM : 1 ≤ M) {ρ : ℝ}
    (hden : 1 - ((M : ℝ) - 1) * ρ ≠ 0) (f : (Fin (L + 1) → Fin (M + 1)) → ℝ) :
    ∑ ω : Fin (L + 2) → Fin (M + 1), pathWeight M (L + 1) ρ ω * f (Fin.tail ω) =
      ∑ ω : Fin (L + 1) → Fin (M + 1), pathWeight M L ρ ω * f ω := by
  rw [← Fintype.sum_equiv (consPathEquiv L M)
    (fun p ↦ pathWeight M (L + 1) ρ (Fin.cons p.1 p.2) * f p.2)
    (fun ω ↦ pathWeight M (L + 1) ρ ω * f (Fin.tail ω))
    (fun p ↦ by rcases p with ⟨p₁, p₂⟩; simp [consPathEquiv])]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  calc
    ∑ s : Fin (M + 1), pathWeight M (L + 1) ρ (Fin.cons s p) * f p
      = (∑ s : Fin (M + 1), mkStat M ρ s * mkTrans M ρ s (p 0)) *
          (∏ k : Fin L, mkTrans M ρ (p k.castSucc) (p k.succ)) * f p := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [pathWeight_cons]
    _ = pathWeight M L ρ p * f p := by
        rw [mkStat_stationary hM hden (p 0)]
        rfl

private lemma sum_pathWeight_prefix {M m : ℕ} (hM : 1 ≤ M) {ρ : ℝ}
    (hden : 1 - ((M : ℝ) - 1) * ρ ≠ 0) :
    ∀ (k : ℕ) (f : (Fin (m + 1) → Fin (M + 1)) → ℝ),
      ∑ ω : Fin (m + k + 1) → Fin (M + 1),
          pathWeight M (m + k) ρ ω * f (fun j ↦ ω ⟨j.val, by omega⟩) =
        ∑ ω : Fin (m + 1) → Fin (M + 1), pathWeight M m ρ ω * f ω
  | 0, f => rfl
  | k + 1, f => by
      have hstep := sum_pathWeight_snoc (M := M) (L := m + k) hM hden
        (fun p ↦ f (fun j ↦ p ⟨j.val, by omega⟩))
      calc
        ∑ ω : Fin (m + (k + 1) + 1) → Fin (M + 1),
            pathWeight M (m + (k + 1)) ρ ω * f (fun j ↦ ω ⟨j.val, by omega⟩)
          = ∑ ω : Fin (m + k + 2) → Fin (M + 1),
              pathWeight M (m + k + 1) ρ ω *
                f (fun j ↦ (Fin.init ω) ⟨j.val, by omega⟩) := rfl
        _ = ∑ ω : Fin (m + k + 1) → Fin (M + 1),
              pathWeight M (m + k) ρ ω * f (fun j ↦ ω ⟨j.val, by omega⟩) := hstep
        _ = ∑ ω : Fin (m + 1) → Fin (M + 1), pathWeight M m ρ ω * f ω :=
            sum_pathWeight_prefix hM hden k f

private lemma sum_pathWeight_shift {M m : ℕ} (hM : 1 ≤ M) {ρ : ℝ}
    (hden : 1 - ((M : ℝ) - 1) * ρ ≠ 0) :
    ∀ (x : ℕ) (f : (Fin (m + 1) → Fin (M + 1)) → ℝ),
      ∑ ω : Fin (m + x + 1) → Fin (M + 1),
          pathWeight M (m + x) ρ ω * f (fun j ↦ ω ⟨x + j.val, by omega⟩) =
        ∑ ω : Fin (m + 1) → Fin (M + 1), pathWeight M m ρ ω * f ω
  | 0, f => by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      congr 2
      ext j
      simp
  | x + 1, f => by
      have hstep := sum_pathWeight_cons (M := M) (L := m + x) hM hden
        (fun p ↦ f (fun j ↦ p ⟨x + j.val, by omega⟩))
      have heq : ∑ ω : Fin (m + (x + 1) + 1) → Fin (M + 1),
            pathWeight M (m + (x + 1)) ρ ω * f (fun j ↦ ω ⟨x + 1 + j.val, by omega⟩) =
          ∑ ω : Fin (m + x + 2) → Fin (M + 1),
            pathWeight M (m + x + 1) ρ ω *
              f (fun j ↦ (Fin.tail ω) ⟨x + j.val, by omega⟩) := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        congr 2
        funext j
        dsimp only [Fin.tail, Fin.succ]
        exact congrArg ω (Fin.ext (by dsimp; omega))
      rw [heq, hstep]
      exact sum_pathWeight_shift hM hden x f

private lemma sum_pathWeight_window {M L m x : ℕ} (hM : 1 ≤ M) {ρ : ℝ}
    (hden : 1 - ((M : ℝ) - 1) * ρ ≠ 0) (hx : x + m ≤ L)
    (f : (Fin (m + 1) → Fin (M + 1)) → ℝ) :
    ∑ ω : Fin (L + 1) → Fin (M + 1),
        pathWeight M L ρ ω * f (fun j ↦ ω ⟨x + j.val, by omega⟩) =
      ∑ ω : Fin (m + 1) → Fin (M + 1), pathWeight M m ρ ω * f ω := by
  have hx' : m + x ≤ L := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx'
  have h1 := sum_pathWeight_prefix (M := M) (m := m + x) hM hden k
    (fun p ↦ f (fun j ↦ p ⟨x + j.val, by omega⟩))
  have h2 := sum_pathWeight_shift (M := M) (m := m) hM hden x f
  have hrew : (fun ω : Fin (m + x + k + 1) → Fin (M + 1) ↦
      pathWeight M (m + x + k) ρ ω * f (fun j ↦ ω ⟨x + j.val, by omega⟩)) =
      fun ω ↦ pathWeight M (m + x + k) ρ ω *
        f (fun j ↦ (fun r : Fin (m + x + 1) ↦ ω ⟨r.val, by omega⟩) ⟨x + j.val, by omega⟩) := rfl
  rw [hrew, h1, h2]

/-- Stationary `(M + 1)`-state Markov chain equilibrium measure on any finite lattice window
`Fin (L + 1)` for `1 ≤ M`, `0 ≤ ρ`, `M * ρ ≤ 1`: constructs nonnegative normalized path weights
supported strictly on `M`-exclusion admissible configurations with density `ρ` and derived pair
correlation `⟨n_x n_{x+M}⟩ = ρ^2 / (1 - (M - 1)ρ)`. -/
theorem ssmep_stationaryMarkov_moments (M L : ℕ) (hM : 1 ≤ M) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hMρ : (M : ℝ) * ρ ≤ 1) :
    ∃ w : (Fin (L + 1) → Fin (M + 1)) → ℝ,
      (∀ ω, 0 ≤ w ω) ∧
      (∑ ω, w ω = 1) ∧
      (∀ ω, w ω ≠ 0 → ∀ a b : Fin (L + 1), a ≠ b → Int.natAbs ((a : ℤ) - b) ≤ M - 1 →
        (if (ω a).val = 0 then (1 : ℝ) else 0) *
          (if (ω b).val = 0 then (1 : ℝ) else 0) = 0) ∧
      (∀ k : Fin (L + 1), ∑ ω, w ω * (if (ω k).val = 0 then (1 : ℝ) else 0) = ρ) ∧
      (∀ (x : ℕ) (hx : x + M ≤ L),
        ∑ ω, w ω *
          (if (ω ⟨x, by omega⟩).val = 0 then (1 : ℝ) else 0) *
          (if (ω ⟨x + M, by omega⟩).val = 0 then (1 : ℝ) else 0) =
          ρ ^ 2 / (1 - ((M : ℝ) - 1) * ρ)) := by
  have hden_pos := ssmep_den_pos hM hρ0 hMρ
  have hden := hden_pos.ne'
  refine ⟨pathWeight M L ρ, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    exact mul_nonneg (mkStat_nonneg hρ0 hMρ _)
      (Finset.prod_nonneg fun _ _ ↦ mkTrans_nonneg hM hρ0 hMρ _ _)
  · have hw := sum_pathWeight_window (M := M) (L := L) (m := 0) (x := 0) hM hden
      (Nat.zero_le L) (fun _ ↦ 1)
    simp only [mul_one] at hw
    rw [hw]
    have h0 : ∑ ω : Fin 1 → Fin (M + 1), pathWeight M 0 ρ ω =
        ∑ s : Fin (M + 1), mkStat M ρ s := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (M + 1))) _ _ fun ω ↦ ?_
      simp [pathWeight]
    rw [h0, sum_mkStat]
  · intro ω hw a b hab hdist
    have hstep : ∀ k : Fin L, mkTrans M ρ (ω k.castSucc) (ω k.succ) ≠ 0 := by
      intro k hk
      apply hw
      unfold pathWeight
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hk, mul_zero]
    have hadv : ∀ (i j : ℕ) (hij : i + j ≤ L) (hj : j ≤ M - 1),
        (ω ⟨i, by omega⟩).val = 0 → (ω ⟨i + j, by omega⟩).val = j := by
      intro i j hij hj hi0
      induction j with
      | zero => simpa using hi0
      | succ j ih =>
        have ihj := ih (by omega) (by omega) hi0
        have hk : i + j < L := by omega
        have hk0 := hstep ⟨i + j, hk⟩
        have hlt : (ω ⟨i + j, by omega⟩).val + 1 < M := by rw [ihj]; omega
        have hk' : mkTrans M ρ (ω ⟨i + j, by omega⟩) (ω ⟨i + j + 1, by omega⟩) ≠ 0 := hk0
        simp only [mkTrans, hlt, ↓reduceIte] at hk'
        split_ifs at hk' with heq
        · change (ω ⟨i + j + 1, by omega⟩).val = j + 1
          omega
        · exact absurd rfl hk'
    by_cases ha0 : (ω a).val = 0
    · by_cases hb0 : (ω b).val = 0
      · exfalso
        have hlt_or : a.val < b.val ∨ b.val < a.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab)
        rcases hlt_or with hlt | hlt
        · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hlt
          have hdist_nat : j + 1 ≤ M - 1 := by omega
          have hval := hadv a.val (j + 1) (by omega) hdist_nat ha0
          have hbeq : (⟨a.val + (j + 1), by omega⟩ : Fin (L + 1)) = b :=
            Fin.ext (by dsimp; omega)
          rw [hbeq, hb0] at hval
          omega
        · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hlt
          have hdist_nat : j + 1 ≤ M - 1 := by omega
          have hval := hadv b.val (j + 1) (by omega) hdist_nat hb0
          have haeq : (⟨b.val + (j + 1), by omega⟩ : Fin (L + 1)) = a :=
            Fin.ext (by dsimp; omega)
          rw [haeq, ha0] at hval
          omega
      · simp [hb0]
    · simp [ha0]
  · intro k
    have hw := sum_pathWeight_window (M := M) (L := L) (m := 0) (x := k.val) hM hden
      (by omega : k.val + 0 ≤ L) (fun (p : Fin 1 → Fin (M + 1)) ↦ mkOcc (p 0))
    have hfun : (fun ω : Fin (L + 1) → Fin (M + 1) ↦
        pathWeight M L ρ ω * (if (ω k).val = 0 then (1 : ℝ) else 0)) =
        fun ω ↦ pathWeight M L ρ ω *
          (fun (p : Fin 1 → Fin (M + 1)) ↦ mkOcc (p 0))
            (fun j ↦ ω ⟨k.val + j.val, by omega⟩) := by
      ext ω
      dsimp only [mkOcc]
      have hidx : (⟨k.val + (0 : Fin 1).val, by omega⟩ : Fin (L + 1)) = k := Fin.ext (by simp)
      simp only [hidx]
    rw [hfun, hw]
    have h0 : ∑ ω : Fin 1 → Fin (M + 1), pathWeight M 0 ρ ω * mkOcc (ω 0) =
        ∑ s : Fin (M + 1), mkStat M ρ s * mkOcc s := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (M + 1))) _ _ fun ω ↦ ?_
      simp [pathWeight]
    rw [h0]
    have hs : ∑ s : Fin (M + 1), mkStat M ρ s * mkOcc s =
        mkStat M ρ (0 : Fin (M + 1)) * mkOcc (0 : Fin (M + 1)) := by
      refine Finset.sum_eq_single (0 : Fin (M + 1)) (fun s _ hne ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ (0 : Fin (M + 1))) h)
      have hs0 : s.val ≠ 0 := fun hv ↦ hne (Fin.ext hv)
      simp [mkOcc, hs0]
    rw [hs]
    have h0M : (0 : ℕ) < M := by omega
    have hst0 : mkStat M ρ (0 : Fin (M + 1)) = ρ := by
      simp only [mkStat, Fin.val_zero, h0M, ↓reduceIte]
    simp [mkOcc, hst0]
  · intro x hx
    have hw := sum_pathWeight_window (M := M) (L := L) (m := M) (x := x) hM hden hx
      (fun (p : Fin (M + 1) → Fin (M + 1)) ↦ mkOcc (p 0) * mkOcc (p (Fin.last M)))
    have hfun : (fun ω : Fin (L + 1) → Fin (M + 1) ↦
        pathWeight M L ρ ω * (if (ω ⟨x, by omega⟩).val = 0 then (1 : ℝ) else 0) *
          (if (ω ⟨x + M, by omega⟩).val = 0 then (1 : ℝ) else 0)) =
        fun ω ↦ pathWeight M L ρ ω *
          (fun (p : Fin (M + 1) → Fin (M + 1)) ↦ mkOcc (p 0) * mkOcc (p (Fin.last M)))
            (fun j ↦ ω ⟨x + j.val, by omega⟩) := by
      ext ω
      simp only [mkOcc, Fin.val_zero, add_zero, Fin.val_last]
      ring
    rw [hfun, hw]
    let ω₀ : Fin (M + 1) → Fin (M + 1) :=
      fun k ↦ if hk : k.val < M then ⟨k.val, by omega⟩ else 0
    have hsingle : ∑ ω : Fin (M + 1) → Fin (M + 1),
          pathWeight M M ρ ω * (mkOcc (ω 0) * mkOcc (ω (Fin.last M))) =
        pathWeight M M ρ ω₀ * (mkOcc (ω₀ 0) * mkOcc (ω₀ (Fin.last M))) := by
      refine Finset.sum_eq_single ω₀ (fun ω _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ ω₀) h)
      by_contra hnz
      have h0ne : mkOcc (ω 0) ≠ 0 := fun h ↦ hnz (by simp [h])
      have hMne : mkOcc (ω (Fin.last M)) ≠ 0 := fun h ↦ hnz (by simp [h])
      have hw0 : (ω 0).val = 0 := by
        dsimp [mkOcc] at h0ne
        split_ifs at h0ne with h
        · exact h
        · exact absurd rfl h0ne
      have hwM : (ω (Fin.last M)).val = 0 := by
        dsimp [mkOcc] at hMne
        split_ifs at hMne with h
        · exact h
        · exact absurd rfl hMne
      have hstep : ∀ k : Fin M, mkTrans M ρ (ω k.castSucc) (ω k.succ) ≠ 0 := by
        intro k hk; apply hnz; unfold pathWeight
        rw [Finset.prod_eq_zero (Finset.mem_univ k) hk]; simp
      have hadvM : ∀ (j : ℕ) (hj : j < M), (ω ⟨j, by omega⟩).val = j := by
        intro j hj
        induction j with
        | zero => exact hw0
        | succ j ih =>
          have ihj := ih (by omega)
          have hk0 := hstep ⟨j, by omega⟩
          have hlt : (ω ⟨j, by omega⟩).val + 1 < M := by rw [ihj]; exact hj
          have hk' : mkTrans M ρ (ω ⟨j, by omega⟩) (ω ⟨j + 1, by omega⟩) ≠ 0 := hk0
          simp only [mkTrans, hlt, ↓reduceIte] at hk'
          split_ifs at hk' with heq
          · change (ω ⟨j + 1, by omega⟩).val = j + 1
            omega
          · exact absurd rfl hk'
      apply hne
      ext k
      by_cases hk : k.val < M
      · simp [ω₀, hk, hadvM k.val hk]
      · have hkM : k = Fin.last M := Fin.ext (by simp; omega)
        subst hkM
        simp [ω₀, hwM]
    rw [hsingle]
    have h0M : (0 : ℕ) < M := by omega
    have hω0 : ω₀ 0 = 0 := by
      dsimp only [ω₀]
      simp only [Fin.val_zero, h0M, ↓reduceDIte]
      rfl
    have hωlast : ω₀ (Fin.last M) = 0 := by
      dsimp only [ω₀]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
    have hoc0 : mkOcc (ω₀ 0) = 1 := by rw [hω0]; simp [mkOcc]
    have hocM : mkOcc (ω₀ (Fin.last M)) = 1 := by rw [hωlast]; simp [mkOcc]
    have hstat0 : mkStat M ρ (ω₀ 0) = ρ := by
      rw [hω0]
      simp only [mkStat, Fin.val_zero, h0M, ↓reduceIte]
    have hprod_eval : ∏ k : Fin M, mkTrans M ρ (ω₀ k.castSucc) (ω₀ k.succ) =
        ρ / (1 - ((M : ℝ) - 1) * ρ) := by
      let kl : Fin M := ⟨M - 1, by omega⟩
      have hprod_eq : ∏ k : Fin M, mkTrans M ρ (ω₀ k.castSucc) (ω₀ k.succ) =
          mkTrans M ρ (ω₀ kl.castSucc) (ω₀ kl.succ) := by
        refine Finset.prod_eq_single kl (fun k _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ kl) h)
        have hlt : k.val + 1 < M := by
          have hk_ne : k.val ≠ M - 1 := fun hv ↦ hne (Fin.ext hv)
          omega
        simp [mkTrans, ω₀, hlt]
      rw [hprod_eq]
      have hkl_succ : kl.succ = Fin.last M := Fin.ext (by simp [kl]; omega)
      rw [hkl_succ, hωlast]
      have hωkl : ω₀ kl.castSucc = ⟨M - 1, by omega⟩ := by
        have hkl_lt : kl.castSucc.val < M := kl.isLt
        dsimp only [ω₀]
        simp only [hkl_lt, ↓reduceDIte]
        exact Fin.ext rfl
      rw [hωkl]
      have hns : ¬ (⟨M - 1, by omega⟩ : Fin (M + 1)).val + 1 < M := by dsimp; omega
      simp [mkTrans, hns]
    rw [hoc0, hocM, mul_one, mul_one, pathWeight, hstat0, hprod_eval]
    ring

/-- Positive normalized local-equilibrium functional on `[i - M, i + M]` realizing the `M`-exclusion
averages `E(1) = 1`, `E(f) ≥ 0` for `f ≥ 0`, `⟨h_i⟩ = ρ / (1 - (M - 1)ρ)`, and
`⟨r_i^+ + r_i^-⟩ = σ(ρ)` for all physical densities `0 ≤ ρ` and `M * ρ ≤ 1`. -/
theorem ssmep_localMarkov_eq_averages (M : ℕ) (hM : 1 ≤ M) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hMρ : (M : ℝ) * ρ ≤ 1) (i : ℤ) :
    ∃ E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ,
      E (fun _ ↦ 1) = 1 ∧
      (∀ f : (ℤ → ℝ) → ℝ, (∀ n : ℤ → ℝ, 0 ≤ f n) → 0 ≤ E f) ∧
      (∀ k : ℤ, i - (M : ℤ) ≤ k → k ≤ i + (M : ℤ) → E (fun n : ℤ → ℝ ↦ n k) = ρ) ∧
      (∀ x : ℤ, i - (M : ℤ) ≤ x → x + (M : ℤ) ≤ i + (M : ℤ) →
        E (fun n : ℤ → ℝ ↦ n x * n (x + (M : ℤ))) = ρ ^ 2 / (1 - ((M : ℝ) - 1) * ρ)) ∧
      E (fun n : ℤ → ℝ ↦ ssmepPotential M n i) = ρ / (1 - ((M : ℝ) - 1) * ρ) ∧
      E (fun n : ℤ → ℝ ↦ ssmepRatePlus M n i + ssmepRateMinus M n i) = ssmepMobility M ρ := by
  have hden := (ssmep_den_pos hM hρ0 hMρ).ne'
  obtain ⟨w, hw_nn, hw_sum, hw_excl, hw_mean, hw_pair⟩ :=
    ssmep_stationaryMarkov_moments M (2 * M) hM hρ0 hMρ
  let embed (ω : Fin (2 * M + 1) → Fin (M + 1)) (k : ℤ) : ℝ :=
    if h : i - (M : ℤ) ≤ k ∧ k ≤ i + (M : ℤ) then
      if (ω ⟨(k - (i - (M : ℤ))).toNat, by omega⟩).val = 0 then 1 else 0
    else 0
  have hemb_at : ∀ (ω : Fin (2 * M + 1) → Fin (M + 1)) (z : ℤ)
      (hz1 : i - (M : ℤ) ≤ z) (hz2 : z ≤ i + (M : ℤ)),
      embed ω z = if (ω ⟨(z - (i - (M : ℤ))).toNat, by omega⟩).val = 0 then 1 else 0 := by
    intro ω z hz1 hz2
    simp only [embed, hz1, hz2, and_self, ↓reduceDIte]
  let E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∑ ω : Fin (2 * M + 1) → Fin (M + 1), w ω * f (embed ω)
      map_add' := fun f g ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  have h1 : E (fun _ ↦ 1) = 1 := by
    dsimp [E]
    simp only [mul_one]
    exact hw_sum
  have hpos : ∀ f : (ℤ → ℝ) → ℝ, (∀ n : ℤ → ℝ, 0 ≤ f n) → 0 ≤ E f := fun f hf ↦
    Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hw_nn ω) (hf (embed ω))
  have hmean : ∀ k : ℤ, i - (M : ℤ) ≤ k → k ≤ i + (M : ℤ) →
      E (fun n : ℤ → ℝ ↦ n k) = ρ := by
    intro k hk1 hk2
    dsimp [E]
    simp_rw [hemb_at _ k hk1 hk2]
    exact hw_mean ⟨(k - (i - (M : ℤ))).toNat, by omega⟩
  have hexcl : ∀ a b : ℤ, i - (M : ℤ) ≤ a → a ≤ i + (M : ℤ) →
      i - (M : ℤ) ≤ b → b ≤ i + (M : ℤ) →
      1 ≤ |a - b| → |a - b| ≤ (M : ℤ) - 1 → ∀ c : (ℤ → ℝ) → ℝ,
      E (fun n : ℤ → ℝ ↦ n a * n b * c n) = 0 := by
    intro a b ha1 ha2 hb1 hb2 hab1 hab2 c
    dsimp [E]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    by_cases hw0 : w ω = 0
    · simp [hw0]
    · have ha_emb := hemb_at ω a ha1 ha2
      have hb_emb := hemb_at ω b hb1 hb2
      let ai : Fin (2 * M + 1) := ⟨(a - (i - (M : ℤ))).toNat, by omega⟩
      let bi : Fin (2 * M + 1) := ⟨(b - (i - (M : ℤ))).toNat, by omega⟩
      have hab_abs : (a - b = |a - b| ∨ b - a = |a - b|) := by
        rcases le_or_gt 0 (a - b) with h | h
        · left; exact (abs_of_nonneg h).symm
        · right; rw [abs_of_neg h]; omega
      have hab_ne : ai ≠ bi := by
        intro h
        have hv := congrArg Fin.val h
        dsimp [ai, bi] at hv
        rcases hab_abs with h1 | h1 <;> omega
      have hdist : Int.natAbs ((ai : ℤ) - bi) ≤ M - 1 := by
        have hai : (ai : ℤ) = a - (i - (M : ℤ)) := by dsimp [ai]; omega
        have hbi : (bi : ℤ) = b - (i - (M : ℤ)) := by dsimp [bi]; omega
        rw [hai, hbi]
        have hsub : a - (i - (M : ℤ)) - (b - (i - (M : ℤ))) = a - b := by ring
        rw [hsub]
        rcases hab_abs with h1 | h1
        · have : Int.natAbs (a - b) = (a - b).toNat := by omega
          omega
        · have : Int.natAbs (a - b) = (b - a).toNat := by omega
          omega
      have hzero := hw_excl ω hw0 ai bi hab_ne hdist
      rw [ha_emb, hb_emb, hzero, zero_mul, mul_zero]
  have hpair : ∀ x : ℤ, i - (M : ℤ) ≤ x → x + (M : ℤ) ≤ i + (M : ℤ) →
      E (fun n : ℤ → ℝ ↦ n x * n (x + (M : ℤ))) = ρ ^ 2 / (1 - ((M : ℝ) - 1) * ρ) := by
    intro x hx1 hx2
    dsimp [E]
    set xn : ℕ := (x - (i - (M : ℤ))).toNat
    have hxn_M : xn + M ≤ 2 * M := by omega
    have hxm : (⟨(x + (M : ℤ) - (i - (M : ℤ))).toNat, by omega⟩ : Fin (2 * M + 1)) =
        ⟨xn + M, by omega⟩ := Fin.ext (by dsimp [xn]; omega)
    have hmul : ∀ ω : Fin (2 * M + 1) → Fin (M + 1),
        w ω * (embed ω x * embed ω (x + (M : ℤ))) =
          w ω * (if (ω ⟨xn, by omega⟩).val = 0 then (1 : ℝ) else 0) *
            (if (ω ⟨xn + M, by omega⟩).val = 0 then (1 : ℝ) else 0) := by
      intro ω
      rw [hemb_at ω x hx1 (by omega), hemb_at ω (x + (M : ℤ)) (by omega) hx2, hxm, mul_assoc]
    simp_rw [hmul]
    exact hw_pair xn hxn_M
  obtain ⟨hpot, hmob⟩ := ssmep_eq_averages_window M hM E ρ i hmean hexcl hpair hden
  exact ⟨E, h1, hpos, hmean, hpair, hpot, hmob⟩

/-! ### 5. Large-`M` Brownian Hard-Rod Scaling Limit -/

/-- Large-`M` Brownian hard-rod limit of SSMEP diffusivity and rescaled mobility. -/
theorem tendsto_ssmep_hardRod_limit {rTil : ℝ} (hr : rTil < 1) :
    Filter.Tendsto (fun M : ℕ ↦ ssmepDiffusivity M (rTil / (M : ℝ)))
      Filter.atTop (nhds (1 / (1 - rTil) ^ 2)) ∧
    Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) * ssmepMobility M (rTil / (M : ℝ)))
      Filter.atTop (nhds (2 * rTil)) := by
  have h1r : 1 - rTil ≠ 0 := by linarith
  have hdiv : Filter.Tendsto (fun M : ℕ ↦ rTil / (M : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hden : Filter.Tendsto (fun M : ℕ ↦ 1 - ((M : ℝ) - 1) * (rTil / (M : ℝ)))
      Filter.atTop (nhds (1 - rTil)) := by
    have hev : (fun M : ℕ ↦ 1 - ((M : ℝ) - 1) * (rTil / (M : ℝ))) =ᶠ[Filter.atTop]
        (fun M : ℕ ↦ (1 - rTil) + rTil / (M : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      ring
    refine Filter.Tendsto.congr' hev.symm ?_
    simpa using tendsto_const_nhds.add hdiv
  refine ⟨?_, ?_⟩
  · simp_rw [ssmepDiffusivity_apply]
    exact tendsto_const_nhds.div (hden.pow 2) (pow_ne_zero 2 h1r)
  · have hev : (fun M : ℕ ↦ (M : ℝ) * ssmepMobility M (rTil / (M : ℝ))) =ᶠ[Filter.atTop]
        (fun M : ℕ ↦ (2 * rTil * (1 - rTil)) / (1 - ((M : ℝ) - 1) * (rTil / (M : ℝ)))) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [ssmepMobility_apply]
      field_simp
    refine Filter.Tendsto.congr' hev.symm ?_
    have hlim : Filter.Tendsto
        (fun M : ℕ ↦ (2 * rTil * (1 - rTil)) / (1 - ((M : ℝ) - 1) * (rTil / (M : ℝ))))
        Filter.atTop (nhds ((2 * rTil * (1 - rTil)) / (1 - rTil))) :=
      tendsto_const_nhds.div hden h1r
    convert hlim using 1
    field_simp

end Papers.arxiv_2601_02319
