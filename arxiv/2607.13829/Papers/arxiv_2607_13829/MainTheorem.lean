module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, "The inversion number of a
   path-reversed tournament: Resolving a conjecture of Belkhechine, Bouaziz, Boudabbous, and
   Pouzet", arXiv:2607.13829, https://arxiv.org/abs/2607.13829. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13829.UpperBound
public import Papers.arxiv_2607_13829.LowerBound

/-!
# Main Theorem: Exact Inversion Number of Path-Reversed Tournaments

This module combines the constructive matching upper bound (`UpperBound`) and the $\mathbb{F}_2$
linear-algebraic lower bound (`LowerBound`) to establish the exact inversion number
$\mathrm{inv}(Q_n) = \lfloor (n - 1) / 2 \rfloor$ for all $n \ge 1$, resolving the conjecture
of Belkhechine, Bouaziz, Boudabbous, and Pouzet:

1. **Exact inversion number (`invNum_pathReversedTournament`,
   `invNum_pathReversedTournament_floor`)**:
   proves `(pathReversedTournament n).invNum = (n - 1) / 2` and
   `((pathReversedTournament n).invNum : ℤ) = Int.floor (((n : ℝ) - 1) / 2)` for every `n ≥ 1`
   (along with the 1-based vertex set counterparts `invNum_pathReversedTournamentIcc` and
   `invNum_pathReversedTournamentIcc_floor`, and the unconditional identity
   `invNum_pathReversedTournament_eq_div`).
2. **Optimality of the matching decycling family
   (`exists_min_decyclingFinset_pathReversedTournament`)**:
   shows that `upperBoundInversionFinset n` is a minimum-cardinality decycling family for
   `pathReversedTournament n` among all finite subset families.
3. **Intended-domain witnesses (`intended_domain_pathReversedTournament_witnesses`)**:
   verifies non-transitivity, decycling optimality, and exact inversion numbers on `Fin 5` and
   `Fin 6`.

## Main declarations

- `invNum_pathReversedTournament`, `invNum_pathReversedTournament_eq_div`,
  `invNum_pathReversedTournament_floor`
- `invNum_pathReversedTournamentIcc`, `invNum_pathReversedTournamentIcc_floor`
- `exists_min_decyclingFinset_pathReversedTournament`
- `intended_domain_pathReversedTournament_witnesses`

## Source correspondence

- `qn_inversion_number_v13.tex`:
  - Section 1: exact inversion number $\mathrm{inv}(Q_n) = \lfloor (n - 1)
    / 2 \rfloor$ for all $n \ge 1$, resolving the conjecture of Belkhechine, Bouaziz, Boudabbous,
    and Pouzet.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_13829

/-- Main theorem: for every `n ≥ 1`, the inversion number of the path-reversed tournament
`pathReversedTournament n` equals `(n - 1) / 2`. -/
theorem invNum_pathReversedTournament (n : ℕ) (hn : 1 ≤ n) :
    (pathReversedTournament n).invNum = (n - 1) / 2 :=
  le_antisymm (invNum_pathReversedTournament_le n hn)
    (div_two_le_invNum_pathReversedTournament n)

/-- Unconditional form of the main theorem for all `n : ℕ` (including `n = 0`, where both sides
equal `0`). -/
theorem invNum_pathReversedTournament_eq_div (n : ℕ) :
    (pathReversedTournament n).invNum = (n - 1) / 2 := by
  cases n with
  | zero =>
    have h0 : (pathReversedTournament 0).invNum = 0 := by
      rw [(isTournament_pathReversedTournament 0).invNum_eq_zero_iff]
      exact ⟨fun u ↦ Fin.elim0 u⟩
    simpa using h0
  | succ m =>
    exact invNum_pathReversedTournament (m + 1) (Nat.succ_pos m)

/-- Exact floor-division identity over `ℝ`: for every `n ≥ 1`,
`((pathReversedTournament n).invNum : ℤ) = Int.floor (((n : ℝ) - 1) / 2)`. -/
theorem invNum_pathReversedTournament_floor (n : ℕ) (hn : 1 ≤ n) :
    ((pathReversedTournament n).invNum : ℤ) = Int.floor (((n : ℝ) - 1) / 2) := by
  rw [invNum_pathReversedTournament n hn]
  have hlo : (((n - 1) / 2 : ℕ) : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
    have hmul : (((n - 1) / 2 : ℕ) : ℝ) * 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (n - 1) 2
    rw [Nat.cast_sub hn, Nat.cast_one] at hmul
    linarith
  have hhi : ((n : ℝ) - 1) / 2 < (((n - 1) / 2 + 1 : ℕ) : ℝ) := by
    have hlt : n - 1 < 2 * ((n - 1) / 2 + 1) := by omega
    have hmul : ((n - 1 : ℕ) : ℝ) < 2 * (((n - 1) / 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast hlt
    rw [Nat.cast_sub hn, Nat.cast_one] at hmul
    linarith
  exact (Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩).symm

/-- Exact inversion number for the 1-based path-reversed tournament `pathReversedTournamentIcc n`
on `{i : ℕ // 1 ≤ i ∧ i ≤ n}` for every `n ≥ 1`. -/
theorem invNum_pathReversedTournamentIcc (n : ℕ) (hn : 1 ≤ n) :
    (pathReversedTournamentIcc n).invNum = (n - 1) / 2 := by
  rw [invNum_pathReversedTournamentIcc_eq]
  exact invNum_pathReversedTournament n hn

/-- Exact floor-division identity for the 1-based path-reversed tournament
`pathReversedTournamentIcc n` for every `n ≥ 1`. -/
theorem invNum_pathReversedTournamentIcc_floor (n : ℕ) (hn : 1 ≤ n) :
    ((pathReversedTournamentIcc n).invNum : ℤ) = Int.floor (((n : ℝ) - 1) / 2) := by
  rw [invNum_pathReversedTournamentIcc_eq]
  exact invNum_pathReversedTournament_floor n hn

/-- For every `n : ℕ`, `pathReversedTournament n` admits a decycling finite set of cardinality
`(n - 1) / 2` that minimizes cardinality over all decycling finite sets. -/
theorem exists_min_decyclingFinset_pathReversedTournament (n : ℕ) :
    ∃ ℱ : Finset (Set (Fin n)),
      ℱ.card = (n - 1) / 2 ∧
        IsDecyclingFinset (pathReversedTournament n) ℱ ∧
        ∀ 𝒢 : Finset (Set (Fin n)),
          IsDecyclingFinset (pathReversedTournament n) 𝒢 → ℱ.card ≤ 𝒢.card := by
  refine ⟨upperBoundInversionFinset n, card_upperBoundInversionFinset n,
    isDecyclingFinset_upperBoundInversionFinset n, fun 𝒢 h𝒢 ↦ ?_⟩
  rw [card_upperBoundInversionFinset, ← invNum_pathReversedTournament_eq_div n,
    invNum_eq_sInf_finset]
  exact Nat.sInf_le ⟨𝒢, le_rfl, h𝒢⟩

/-- Non-degenerate intended-domain sanity checks: `pathReversedTournament 5` is a non-transitive
tournament, `upperBoundInversionFinset 5` is a decycling family of cardinality `2`, and
`pathReversedTournament 5` and `pathReversedTournament 6` both have inversion number `2`. -/
theorem intended_domain_pathReversedTournament_witnesses :
    (pathReversedTournament 5).IsTournament ∧
      ¬ IsTrans (Fin 5) (pathReversedTournament 5).Adj ∧
      IsDecyclingFinset (pathReversedTournament 5) (upperBoundInversionFinset 5) ∧
      (upperBoundInversionFinset 5).card = 2 ∧
      (pathReversedTournament 5).invNum = 2 ∧
      (pathReversedTournament 6).invNum = 2 := by
  refine ⟨isTournament_pathReversedTournament 5, fun htrans ↦ ?_,
    isDecyclingFinset_upperBoundInversionFinset 5, by simp,
    by simp [invNum_pathReversedTournament], by simp [invNum_pathReversedTournament]⟩
  have h02 : (pathReversedTournament 5).Adj 0 2 :=
    pathReversedTournament_adj_of_add_one_lt (by decide)
  have h21 : (pathReversedTournament 5).Adj 2 1 :=
    pathReversedTournament_adj_succ (i := (1 : Fin 5)) (by decide)
  exact not_pathReversedTournament_adj_succ (i := (0 : Fin 5)) (by decide)
    (htrans.trans 0 2 1 h02 h21)

end Papers.arxiv_2607_13829
