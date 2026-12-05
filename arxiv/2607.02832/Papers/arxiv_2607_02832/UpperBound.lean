module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "North-East Lattice Paths
   with Few Collinear Vertices", arXiv:2607.02832 (v1), https://arxiv.org/abs/2607.02832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2607_02832.Defs

import Papers.arxiv_2607_02832.Encoding
import Papers.arxiv_2607_02832.FareyApprox

/-!
# Density Increment, Stopping Outside the Central Range, and the Upper Bound on `A(k)`

This module formalizes the density-increment argument and the asymptotic upper bound on `A(k)`
from Samuel Korsky, *North-East Lattice Paths with Few Collinear Vertices* (`arXiv:2607.02832v1`),
proving under standard Lean axioms that every north-east lattice path avoiding `k` collinear
vertices has bounded length and that `log A(k) ≤ (2 / e + o(1)) (k - 1)^2` as `k → ∞`.

## Main declarations

- `Papers.arxiv_2607_02832.exists_proper_subinterval_density_increment_same_side` and
  `Papers.arxiv_2607_02832.exists_proper_subinterval_density_increment`: subinterval density
  increment away from `1 / 2` inside the central density range.
- `Papers.arxiv_2607_02832.exists_horizontal_level_gt_of_intervalDensity_lt`,
  `Papers.arxiv_2607_02832.exists_vertical_level_gt_of_intervalDensity_gt`, and
  `Papers.arxiv_2607_02832.le_two_mul_of_not_mem_centralDensityRange`: stopping outside the
  central density range via horizontal and vertical pigeonhole bounds.
- `Papers.arxiv_2607_02832.bddAbove_validMoveCounts` and
  `Papers.arxiv_2607_02832.isGreatest_maxNoCollinearMoves`: finiteness and attainment of `A(k)`.
- `Papers.arxiv_2607_02832.eventually_log_maxNoCollinearMoves_le` and
  `Papers.arxiv_2607_02832.exists_isLittleO_log_maxNoCollinearMoves_le`: the asymptotic upper
  bound `log A(k) ≤ (2 / e + o(1)) (k - 1)^2`.

## Source correspondence

- `Gerver.tex` (`arXiv:2607.02832v1`):
  - : `exists_proper_subinterval_density_increment_same_side`,
    `exists_proper_subinterval_density_increment`.
  - : `exists_horizontal_level_gt_of_intervalDensity_lt`,
    `exists_vertical_level_gt_of_intervalDensity_gt`,
    `intervalDensity_mem_centralDensityRange_of_gt`,
    `le_two_mul_of_not_mem_centralDensityRange`.
  -  and : `log_length_le_of_avoidsCollinear`,
    `bddAbove_validMoveCounts`, `isGreatest_maxNoCollinearMoves`,
    `eventually_log_maxNoCollinearMoves_le`, `exists_isLittleO_log_maxNoCollinearMoves_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02832

/-! ### Density increment inside the central range -/

private lemma abs_sub_half_eq_add_of_ge {α α' : ℝ} (h1 : 1 / 2 ≤ α) (h2 : α ≤ α') :
    |α' - 1 / 2| = |α - 1 / 2| + |α' - α| := by
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

private lemma abs_sub_half_eq_add_of_le {α α' : ℝ} (h1 : α ≤ 1 / 2) (h2 : α' ≤ α) :
    |α' - 1 / 2| = |α - 1 / 2| + |α' - α| := by
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  ring

private lemma increment_lb_pos {H L : ℝ} (hH : 0 < H) (hL : 4 * H ^ 2 ≤ L) :
    0 < 1 / (4 * H ^ 2) - (1 / 2 : ℝ) / L := by
  have hhalf : (1 / 2 : ℝ) / L ≤ (1 / 2 : ℝ) / (4 * H ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hL
  have hdiff : 1 / (4 * H ^ 2) - (1 / 2 : ℝ) / (4 * H ^ 2) = 1 / (8 * H ^ 2) := by ring
  have hpos : 0 < 1 / (8 * H ^ 2) := by positivity
  linarith

/-- Explicit same-side subinterval density increment: for `k ≥ 2`, any north-east lattice path
avoiding `k` collinear vertices and any interval `[u, u + L]` of length `L ≥ 4 (k - 1)^2` whose
density lies in `centralDensityRange (k - 1)` admits a proper subinterval `[u', u' + L']` moving
farther from `1 / 2` on the same side with relative increment at least
`1 / (4 (k - 1)^2) - 1 / (2 L)`. -/
theorem exists_proper_subinterval_density_increment_same_side {n k : ℕ} (hk : 2 ≤ k)
    (P : NorthEastPath n) (hP : P.AvoidsCollinear k) {u L : ℕ} (huL : u + L ≤ n)
    (hL : 4 * ((k - 1 : ℕ) : ℝ) ^ 2 ≤ (L : ℝ))
    (hα : P.intervalDensity u L ∈ centralDensityRange (k - 1)) :
    ∃ u' L' : ℕ, u ≤ u' ∧ u' + L' ≤ u + L ∧ 0 < L' ∧ L' < L ∧
      |P.intervalDensity u' L' - 1 / 2| =
        |P.intervalDensity u L - 1 / 2| + |P.intervalDensity u' L' - P.intervalDensity u L| ∧
      1 / (4 * ((k - 1 : ℕ) : ℝ) ^ 2) - (1 / 2 : ℝ) / (L : ℝ) ≤
        ((L' : ℝ) / (L : ℝ)) * |P.intervalDensity u' L' - P.intervalDensity u L| := by
  classical
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hL4 : 4 ≤ L := by exact_mod_cast (by simpa using hL : (4 : ℝ) ≤ (L : ℝ))
    exact False.elim (P.not_avoidsCollinear_two_of_pos (by omega) hP)
  set h : ℕ := k - 1
  have hh : 2 ≤ h := by omega
  have hh1 : 1 ≤ h := by omega
  have hH_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hL
  set α : ℝ := P.intervalDensity u L
  rcases exists_coprime_farey_mediant_approx (centralDensityRange_subset_Icc hh1 hα) hh with
    ⟨p, q, _hcop, _hp0, _hpq, hq1, _hq2h, hfarey⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show (0 : ℤ) < q by omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  let d : Fin (L + 1) → ℤ :=
    fun t ↦ q * (P.northCountAt (u + t.1) - P.northCountAt u) - p * (t.1 : ℤ)
  have hd_mult : ∀ c : ℤ, (Finset.univ.filter fun t : Fin (L + 1) ↦ d t = c).card ≤ h := by
    intro c
    let uFin : Fin (n + 1) := ⟨u, by omega⟩
    let c₀ : ℤ := P.slopeSeq p q uFin
    have hq_ne : q ≠ 0 := by omega
    refine (Finset.card_le_card_of_injOn
      (fun t : Fin (L + 1) ↦ (⟨u + t.1, by omega⟩ : Fin (n + 1))) ?_ ?_).trans
      (P.card_filter_slopeSeq_le (p := p) (by omega) hP (Or.inr hq_ne) (c + c₀))
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      dsimp only [d] at ht
      rw [P.northCountAt_of_le (by omega), P.northCountAt_of_le (by omega)] at ht
      simp only [c₀, uFin, NorthEastPath.slopeSeq_apply, Nat.cast_add]; linarith
    · intro t₁ _ t₂ _ heq
      simp only [Fin.mk.injEq] at heq; ext; omega
  have hd_range : ((L : ℝ) + 1) / (h : ℝ) - 1 ≤ (seqRange d : ℝ) :=
    le_seqRange_of_card_fiber_le hh1 d hd_mult
  have hS_total : ((P.northCountAt (u + L) - P.northCountAt u : ℤ) : ℝ) = α * (L : ℝ) := by
    have hdef : α = ((P.northCountAt (u + L) - P.northCountAt u : ℤ) : ℝ) / (L : ℝ) :=
      P.intervalDensity_def u L
    rw [hdef, div_mul_cancel₀ _ hL_pos.ne']
  let endIdx : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  have hdL : (d endIdx : ℝ) = (L : ℝ) * (q : ℝ) * (α - (p : ℝ) / (q : ℝ)) := by
    have hdL_int : d endIdx = q * (P.northCountAt (u + L) - P.northCountAt u) - p * (L : ℤ) := rfl
    rw [hdL_int, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, hS_total]
    field_simp [hq_pos.ne']
  have hdL_abs : |(d endIdx : ℝ)| = (L : ℝ) * (q : ℝ) * |α - (p : ℝ) / (q : ℝ)| := by
    rw [hdL, abs_mul, abs_of_pos (mul_pos hL_pos hq_pos)]
  let F : Fin (L + 1) → ℝ := fun t ↦ (d t : ℝ) - ((t.1 : ℝ) / (L : ℝ)) * (d endIdx : ℝ)
  have hF_eq : ∀ t : Fin (L + 1),
      F t = (q : ℝ) *
        (((P.northCountAt (u + t.1) - P.northCountAt u : ℤ) : ℝ) - α * (t.1 : ℝ)) := by
    intro t
    have hdt : (d t : ℝ) =
        (q : ℝ) * ((P.northCountAt (u + t.1) - P.northCountAt u : ℤ) : ℝ) -
          (p : ℝ) * (t.1 : ℝ) := by
      dsimp only [d]
      push_cast
      rfl
    dsimp only [F]
    rw [hdt, hdL]
    field_simp [hL_pos.ne', hq_pos.ne']
    ring
  have hF0 : F 0 = 0 := by simp [hF_eq]
  have hFL : F endIdx = 0 := by simp [F, endIdx, div_self hL_pos.ne']
  rcases exists_sub_eq_seqRange d with ⟨t_max, t_min, ht_diff⟩
  let t : Fin (L + 1) := if |F t_min| ≤ |F t_max| then t_max else t_min
  have hFt_two : (seqRange d : ℝ) - |(d endIdx : ℝ)| ≤ 2 * |F t| := by
    have hchord_bound :
        |((t_max.1 : ℝ) - (t_min.1 : ℝ)) / (L : ℝ) * (d endIdx : ℝ)| ≤ |(d endIdx : ℝ)| := by
      rw [abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [abs_div, abs_of_pos hL_pos, div_le_one hL_pos, abs_sub_le_iff]
      have h1 : (t_max.1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.le_of_lt_succ t_max.2
      have h2 : (t_min.1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.le_of_lt_succ t_min.2
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) t_min.1],
        by linarith [Nat.cast_nonneg (α := ℝ) t_max.1]⟩
    have hF_diff : (seqRange d : ℝ) - |(d endIdx : ℝ)| ≤ F t_max - F t_min := by
      have hcast : (d t_max : ℝ) - (d t_min : ℝ) = (seqRange d : ℝ) := by exact_mod_cast ht_diff
      have hsub : F t_max - F t_min =
          ((d t_max : ℝ) - (d t_min : ℝ)) -
            ((t_max.1 : ℝ) - (t_min.1 : ℝ)) / (L : ℝ) * (d endIdx : ℝ) := by
        dsimp only [F]; ring
      rw [hsub, hcast]
      linarith [le_abs_self (((t_max.1 : ℝ) - (t_min.1 : ℝ)) / (L : ℝ) * (d endIdx : ℝ))]
    have habs_sum : F t_max - F t_min ≤ |F t_max| + |F t_min| := by
      linarith [le_abs_self (F t_max), neg_le_abs (F t_min)]
    have hmax2 : |F t_max| + |F t_min| ≤ 2 * |F t| := by
      dsimp only [t]; split_ifs <;> linarith
    linarith
  have hFt_div_lb :
      1 / (4 * (h : ℝ) ^ 2) - (1 / 2 : ℝ) / (L : ℝ) ≤ |F t| / ((q : ℝ) * (L : ℝ)) := by
    have hnum_lb :
        (L : ℝ) * (1 / (h : ℝ) - (q : ℝ) * |α - (p : ℝ) / (q : ℝ)|) + 1 / (h : ℝ) - 1 ≤
          2 * |F t| := by
      have hsplit : ((L : ℝ) + 1) / (h : ℝ) = (L : ℝ) * (1 / (h : ℝ)) + 1 / (h : ℝ) := by
        rw [add_div]; ring
      linarith [hd_range, hdL_abs, hFt_two]
    have hloss : (1 - 1 / (h : ℝ)) / (2 * (q : ℝ) * (L : ℝ)) ≤ (1 / 2 : ℝ) / (L : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      have hinv_pos : (0 : ℝ) < 1 / (h : ℝ) := by positivity
      nlinarith
    have hdiv2 :
        1 / (2 * (q : ℝ)) * (1 / (h : ℝ) - (q : ℝ) * |α - (p : ℝ) / (q : ℝ)|) -
            (1 - 1 / (h : ℝ)) / (2 * (q : ℝ) * (L : ℝ)) ≤
          |F t| / ((q : ℝ) * (L : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hq_pos hL_pos)]
      have hlhs :
          (1 / (2 * (q : ℝ)) * (1 / (h : ℝ) - (q : ℝ) * |α - (p : ℝ) / (q : ℝ)|) -
              (1 - 1 / (h : ℝ)) / (2 * (q : ℝ) * (L : ℝ))) * ((q : ℝ) * (L : ℝ)) =
            ((L : ℝ) * (1 / (h : ℝ) - (q : ℝ) * |α - (p : ℝ) / (q : ℝ)|) +
              1 / (h : ℝ) - 1) / 2 := by
        field_simp [hq_pos.ne', hL_pos.ne']; ring
      rw [hlhs]; linarith
    linarith [hfarey]
  have hFt_pos : 0 < |F t| :=
    (div_pos_iff_of_pos_right (mul_pos hq_pos hL_pos)).mp
      (lt_of_lt_of_le (increment_lb_pos hH_pos hL) hFt_div_lb)
  have hFt_ne : F t ≠ 0 := abs_pos.mp hFt_pos
  have ht_pos : 0 < t.1 := by
    by_contra ht0
    have ht_zero : t = 0 := Fin.ext ((Nat.eq_zero_of_not_pos ht0).trans (Fin.val_zero _).symm)
    exact hFt_ne (ht_zero ▸ hF0)
  have ht_lt : t.1 < L := by
    refine lt_of_le_of_ne (Nat.le_of_lt_succ t.2) fun htL ↦ hFt_ne ?_
    have ht_end : t = endIdx := by ext; exact htL
    exact ht_end ▸ hFL
  set m : ℕ := t.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr ht_pos
  have hLm_pos : (0 : ℝ) < ((L - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLm_cast : ((L - m : ℕ) : ℝ) = (L : ℝ) - (m : ℝ) := Nat.cast_sub ht_lt.le
  have hpref_diff : P.intervalDensity u m - α = F t / ((q : ℝ) * (m : ℝ)) := by
    rw [P.intervalDensity_def u m, hF_eq t]
    change ((P.northCountAt (u + m) - P.northCountAt u : ℤ) : ℝ) / (m : ℝ) - α =
      (q : ℝ) * (((P.northCountAt (u + m) - P.northCountAt u : ℤ) : ℝ) - α * (m : ℝ)) /
        ((q : ℝ) * (m : ℝ))
    field_simp [hq_pos.ne', hm_pos.ne']
  have hpref_prod :
      ((m : ℝ) / (L : ℝ)) * |P.intervalDensity u m - α| = |F t| / ((q : ℝ) * (L : ℝ)) := by
    rw [hpref_diff, abs_div, abs_of_pos (mul_pos hq_pos hm_pos)]
    field_simp [hq_pos.ne', hm_pos.ne', hL_pos.ne']
  have hsuff_diff :
      P.intervalDensity (u + m) (L - m) - α = -F t / ((q : ℝ) * ((L - m : ℕ) : ℝ)) := by
    have hadd : u + m + (L - m) = u + L := by omega
    have hS_split :
        ((P.northCountAt (u + L) - P.northCountAt (u + m) : ℤ) : ℝ) =
          α * (L : ℝ) - ((P.northCountAt (u + m) - P.northCountAt u : ℤ) : ℝ) := by
      rw [← hS_total]; push_cast; ring
    rw [P.intervalDensity_def (u + m) (L - m), hadd, hS_split, hF_eq t, hLm_cast]
    change (α * (L : ℝ) - ((P.northCountAt (u + m) - P.northCountAt u : ℤ) : ℝ)) /
        ((L : ℝ) - (m : ℝ)) - α =
      -((q : ℝ) * (((P.northCountAt (u + m) - P.northCountAt u : ℤ) : ℝ) - α * (m : ℝ))) /
        ((q : ℝ) * ((L : ℝ) - (m : ℝ)))
    have hLm_ne : (L : ℝ) - (m : ℝ) ≠ 0 := by rw [← hLm_cast]; exact hLm_pos.ne'
    field_simp [hq_pos.ne', hLm_ne]; ring
  have hsuff_prod :
      (((L - m : ℕ) : ℝ) / (L : ℝ)) * |P.intervalDensity (u + m) (L - m) - α| =
        |F t| / ((q : ℝ) * (L : ℝ)) := by
    rw [hsuff_diff, abs_div, abs_neg, abs_of_pos (mul_pos hq_pos hLm_pos)]
    field_simp [hq_pos.ne', hLm_pos.ne', hL_pos.ne']
  rcases le_or_gt (1 / 2 : ℝ) α with hα_side | hα_side
  · rcases lt_or_gt_of_ne hFt_ne with hFt_sign | hFt_sign
    · refine ⟨u + m, L - m, by omega, by omega, by omega, by omega,
        abs_sub_half_eq_add_of_ge hα_side ?_, hFt_div_lb.trans_eq hsuff_prod.symm⟩
      have hpos : 0 < P.intervalDensity (u + m) (L - m) - α := by
        rw [hsuff_diff]; exact div_pos (neg_pos.mpr hFt_sign) (mul_pos hq_pos hLm_pos)
      linarith
    · refine ⟨u, m, le_rfl, by omega, ht_pos, ht_lt,
        abs_sub_half_eq_add_of_ge hα_side ?_, hFt_div_lb.trans_eq hpref_prod.symm⟩
      have hpos : 0 < P.intervalDensity u m - α := by
        rw [hpref_diff]; exact div_pos hFt_sign (mul_pos hq_pos hm_pos)
      linarith
  · rcases lt_or_gt_of_ne hFt_ne with hFt_sign | hFt_sign
    · refine ⟨u, m, le_rfl, by omega, ht_pos, ht_lt,
        abs_sub_half_eq_add_of_le hα_side.le ?_, hFt_div_lb.trans_eq hpref_prod.symm⟩
      have hneg : P.intervalDensity u m - α < 0 := by
        rw [hpref_diff]; exact div_neg_of_neg_of_pos hFt_sign (mul_pos hq_pos hm_pos)
      linarith
    · refine ⟨u + m, L - m, by omega, by omega, by omega, by omega,
        abs_sub_half_eq_add_of_le hα_side.le ?_, hFt_div_lb.trans_eq hsuff_prod.symm⟩
      have hneg : P.intervalDensity (u + m) (L - m) - α < 0 := by
        rw [hsuff_diff]
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hFt_sign) (mul_pos hq_pos hLm_pos)
      linarith

/-- Subinterval density increment inside the central range: there exist absolute constants
`C₀, C₁ > 0` such that on every interval `[u, u + L]` of length `L ≥ C₀ (k - 1)^2` in a
`k`-collinear avoiding north-east lattice path (`k ≥ 2`) whose density lies in
`centralDensityRange (k - 1)`, some proper subinterval `[u', u' + L']` has density strictly
farther from `1 / 2` and satisfies
`(L' / L) * |α(I') - α(I)| ≥ 1 / (4 (k - 1)^2) - C₁ / L`. -/
theorem exists_proper_subinterval_density_increment :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      ∀ {n k : ℕ}, 2 ≤ k → ∀ (P : NorthEastPath n), P.AvoidsCollinear k →
        ∀ {u L : ℕ}, u + L ≤ n → C₀ * ((k - 1 : ℕ) : ℝ) ^ 2 ≤ (L : ℝ) →
          P.intervalDensity u L ∈ centralDensityRange (k - 1) →
          ∃ u' L' : ℕ, u ≤ u' ∧ u' + L' ≤ u + L ∧ 0 < L' ∧ L' < L ∧
            |P.intervalDensity u L - 1 / 2| < |P.intervalDensity u' L' - 1 / 2| ∧
            1 / (4 * ((k - 1 : ℕ) : ℝ) ^ 2) - C₁ / (L : ℝ) ≤
              ((L' : ℝ) / (L : ℝ)) * |P.intervalDensity u' L' - P.intervalDensity u L| := by
  refine ⟨4, 1 / 2, by norm_num, by norm_num, ?_⟩
  intro n k hk P hP u L huL hL hα
  rcases exists_proper_subinterval_density_increment_same_side hk P hP huL hL hα with
    ⟨u', L', hu', hu'L', hL'0, hL'lt, hside, hinc⟩
  have hH_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hL
  have hL'_pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr hL'0
  have hη_pos : 0 < |P.intervalDensity u' L' - P.intervalDensity u L| :=
    pos_of_mul_pos_right (lt_of_lt_of_le (increment_lb_pos hH_pos hL) hinc)
      (div_pos hL'_pos hL_pos).le
  exact ⟨u', L', hu', hu'L', hL'0, hL'lt, by linarith, hinc⟩

/-! ### Stopping outside the central density range -/

private lemma exists_level_gt_of_monotone_span_lt {n h u L : ℕ}
    (g : Fin (n + 1) → ℤ) (hg : Monotone g) (huL : u + L ≤ n) (hL : 2 * h < L)
    (hspan : 2 * (h : ℝ) * ((g ⟨u + L, by omega⟩ - g ⟨u, by omega⟩ : ℤ) : ℝ) < (L : ℝ)) :
    ∃ c : ℤ,
      h < (Finset.univ.filter fun t : Fin (n + 1) ↦ u ≤ t.1 ∧ t.1 ≤ u + L ∧ g t = c).card := by
  classical
  let I : Finset (Fin (n + 1)) := Finset.univ.filter fun t : Fin (n + 1) ↦ u ≤ t.1 ∧ t.1 ≤ u + L
  have hI_card : I.card = L + 1 := by
    calc
      I.card = (Finset.univ : Finset (Fin (L + 1))).card := by
        refine Finset.card_bij (fun t ht ↦ (⟨t.1 - u, by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          omega⟩ : Fin (L + 1))) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro t₁ ht₁ t₂ ht₂ heq
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          simp only [Fin.mk.injEq] at heq
          ext; omega
        · intro j _
          refine ⟨⟨u + j.1, by omega⟩, ?_, by ext; dsimp; omega⟩
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      _ = L + 1 := Fintype.card_fin (L + 1)
  let c₀ : ℤ := g ⟨u, by omega⟩
  let c₁ : ℤ := g ⟨u + L, by omega⟩
  have hc_le : c₀ ≤ c₁ := hg (Fin.mk_le_mk.mpr (Nat.le_add_right u L))
  let Δ : ℕ := (c₁ - c₀).toNat
  have hΔ_cast : (Δ : ℤ) = c₁ - c₀ := Int.toNat_of_nonneg (sub_nonneg.mpr hc_le)
  have hΔ_lt : 2 * h * Δ < L := by
    have hR : ((2 * h * Δ : ℕ) : ℝ) < (L : ℝ) := by
      have hcast : ((Δ : ℤ) : ℝ) = ((c₁ - c₀ : ℤ) : ℝ) := by rw [hΔ_cast]
      push_cast
      simpa [c₀, c₁, ← hcast] using hspan
    exact_mod_cast hR
  let Y : Finset ℤ := I.image g
  have hY_card : Y.card ≤ Δ + 1 := by
    calc
      Y.card ≤ (Finset.range (Δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun c : ℤ ↦ (c - c₀).toNat) ?_ ?_
        · intro c hc
          simp only [Y, I, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_range] at hc ⊢
          rcases hc with ⟨t, ⟨ht1, ht2⟩, rfl⟩
          have hlo : c₀ ≤ g t := hg (Fin.mk_le_mk.mpr ht1)
          have hhi : g t ≤ c₁ := hg (Fin.mk_le_mk.mpr ht2)
          omega
        · intro a₁ ha₁ a₂ ha₂ heq
          dsimp only at heq
          simp only [Y, I, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and] at ha₁ ha₂
          rcases ha₁ with ⟨t₁, ⟨ht₁, _⟩, rfl⟩
          rcases ha₂ with ⟨t₂, ⟨ht₂, _⟩, rfl⟩
          have hlo₁ : c₀ ≤ g t₁ := hg (Fin.mk_le_mk.mpr ht₁)
          have hlo₂ : c₀ ≤ g t₂ := hg (Fin.mk_le_mk.mpr ht₂)
          omega
      _ = Δ + 1 := Finset.card_range (Δ + 1)
  by_contra h_all
  push Not at h_all
  have hsum : L + 1 ≤ (Δ + 1) * h := by
    calc
      L + 1 = I.card := hI_card.symm
      _ = ∑ c ∈ Y, (I.filter fun t ↦ g t = c).card := Finset.card_eq_sum_card_image g I
      _ ≤ ∑ _c ∈ Y, h := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        have hfilt : (I.filter fun t ↦ g t = c) =
            Finset.univ.filter fun t : Fin (n + 1) ↦ u ≤ t.1 ∧ t.1 ≤ u + L ∧ g t = c := by
          ext t; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
        rw [hfilt]; exact h_all c
      _ = Y.card * h := by simp
      _ ≤ (Δ + 1) * h := Nat.mul_le_mul_right h hY_card
  have hprod : 2 * (Δ * h) < L := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hΔ_lt
  have hsum' : L + 1 ≤ Δ * h + h := by simpa [Nat.add_mul] using hsum
  omega

/-- If an interval `[u, u + L]` of length `L > 2 h` (`h ≥ 1`) in a north-east lattice path has
north-step density strictly below `1 / (2 h)`, then more than `h` visited vertices in `[u, u + L]`
lie on a common horizontal line `y = c`. -/
theorem exists_horizontal_level_gt_of_intervalDensity_lt {n h u L : ℕ} (hh : 1 ≤ h)
    (P : NorthEastPath n) (huL : u + L ≤ n) (hL : 2 * h < L)
    (hα : P.intervalDensity u L < 1 / (2 * (h : ℝ))) :
    ∃ y : ℤ,
      h < (Finset.univ.filter fun t : Fin (n + 1) ↦
        u ≤ t.1 ∧ t.1 ≤ u + L ∧ (P.vertex t).2 = y).card := by
  have h2h_pos : (0 : ℝ) < 2 * (h : ℝ) := by
    have : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_mono : Monotone (fun t : Fin (n + 1) ↦ (P.vertex t).2) := by
    intro a b hab
    dsimp only
    rw [← P.northCount_def a, ← P.northCount_def b]
    exact P.northCount_mono hab
  refine exists_level_gt_of_monotone_span_lt (fun t ↦ (P.vertex t).2) hg_mono huL hL ?_
  have hdiff :
      (P.vertex ⟨u + L, by omega⟩).2 - (P.vertex ⟨u, by omega⟩).2 =
        P.northCountAt (u + L) - P.northCountAt u := by
    rw [P.northCountAt_of_le huL, P.northCountAt_of_le (by omega),
      P.northCount_def, P.northCount_def]
  rw [hdiff]
  rw [P.intervalDensity_def u L, div_lt_div_iff₀ hL_pos h2h_pos] at hα
  linarith

/-- If an interval `[u, u + L]` of length `L > 2 h` (`h ≥ 1`) in a north-east lattice path has
north-step density strictly above `1 - 1 / (2 h)`, then more than `h` visited vertices in
`[u, u + L]` lie on a common vertical line `x = c`. -/
theorem exists_vertical_level_gt_of_intervalDensity_gt {n h u L : ℕ} (hh : 1 ≤ h)
    (P : NorthEastPath n) (huL : u + L ≤ n) (hL : 2 * h < L)
    (hα : 1 - 1 / (2 * (h : ℝ)) < P.intervalDensity u L) :
    ∃ x : ℤ,
      h < (Finset.univ.filter fun t : Fin (n + 1) ↦
        u ≤ t.1 ∧ t.1 ≤ u + L ∧ (P.vertex t).1 = x).card := by
  have h2h_pos : (0 : ℝ) < 2 * (h : ℝ) := by
    have : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  refine exists_level_gt_of_monotone_span_lt (fun t ↦ (P.vertex t).1) P.fst_mono huL hL ?_
  have hdiff :
      (P.vertex ⟨u + L, by omega⟩).1 - (P.vertex ⟨u, by omega⟩).1 =
        (L : ℤ) - (P.northCountAt (u + L) - P.northCountAt u) := by
    rw [P.fst_eq_sub_northCount ⟨u + L, by omega⟩, P.fst_eq_sub_northCount ⟨u, by omega⟩,
      P.northCountAt_of_le huL, P.northCountAt_of_le (by omega)]
    dsimp only; push_cast; ring
  rw [hdiff]
  have hsub_lt : 1 - P.intervalDensity u L < 1 / (2 * (h : ℝ)) := by linarith
  have hlhs :
      1 - P.intervalDensity u L =
        (((L : ℤ) - (P.northCountAt (u + L) - P.northCountAt u) : ℤ) : ℝ) / (L : ℝ) := by
    rw [P.intervalDensity_def u L]; push_cast; field_simp [hL_pos.ne']
  rw [hlhs, div_lt_div_iff₀ hL_pos h2h_pos] at hsub_lt
  linarith

/-- Every interval `[u, u + L]` of length `L > 2 (k - 1)` in a north-east lattice path avoiding
`k` collinear vertices (`k ≥ 2`) has north-step density inside `centralDensityRange (k - 1)`. -/
theorem intervalDensity_mem_centralDensityRange_of_gt {n k u L : ℕ} (hk : 2 ≤ k)
    (P : NorthEastPath n) (hP : P.AvoidsCollinear k) (huL : u + L ≤ n)
    (hL : 2 * (k - 1) < L) :
    P.intervalDensity u L ∈ centralDensityRange (k - 1) := by
  rw [mem_centralDensityRange_iff]
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    rcases exists_horizontal_level_gt_of_intervalDensity_lt (by omega) P huL hL hlt with ⟨y, hy⟩
    have hsub :
        (Finset.univ.filter fun t : Fin (n + 1) ↦
            u ≤ t.1 ∧ t.1 ≤ u + L ∧ (P.vertex t).2 = y).card ≤
          (Finset.univ.filter fun t : Fin (n + 1) ↦ (P.vertex t).2 = y).card := by
      refine Finset.card_le_card fun t ht ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht.2.2
    have hbound := P.card_filter_snd_le (by omega) hP y
    omega
  · by_contra hgt
    push Not at hgt
    rcases exists_vertical_level_gt_of_intervalDensity_gt (by omega) P huL hL hgt with ⟨x, hx⟩
    have hsub :
        (Finset.univ.filter fun t : Fin (n + 1) ↦
            u ≤ t.1 ∧ t.1 ≤ u + L ∧ (P.vertex t).1 = x).card ≤
          (Finset.univ.filter fun t : Fin (n + 1) ↦ (P.vertex t).1 = x).card := by
      refine Finset.card_le_card fun t ht ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht.2.2
    have hbound := P.card_filter_fst_le (by omega) hP x
    omega

/-- Any interval `[u, u + L]` in a `k`-collinear avoiding north-east lattice path (`k ≥ 2`) whose
density lies outside `centralDensityRange (k - 1)` has length at most `2 (k - 1)`. -/
theorem le_two_mul_of_not_mem_centralDensityRange {n k u L : ℕ} (hk : 2 ≤ k)
    (P : NorthEastPath n) (hP : P.AvoidsCollinear k) (huL : u + L ≤ n)
    (hα : P.intervalDensity u L ∉ centralDensityRange (k - 1)) :
    L ≤ 2 * (k - 1) := by
  by_contra hgt
  exact hα (intervalDensity_mem_centralDensityRange_of_gt hk P hP huL (by omega))

/-! ### Quantitative upper bound, finiteness of `A(k)`, and asymptotic main theorem -/

private lemma log_le_div_exp_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  rw [le_div_iff₀ (Real.exp_pos 1), mul_comm]
  exact Real.exp_one_mul_le_exp.trans_eq (Real.exp_log hx)

private lemma gamma_pos_of_two_le {h : ℕ} (hh : 2 ≤ h) :
    0 < 1 / (4 * (h : ℝ) ^ 2) - (1 / 2 : ℝ) / ((h : ℝ) ^ 4) := by
  have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hH_pos : (0 : ℝ) < (h : ℝ) := by linarith
  have heq :
      1 / (4 * (h : ℝ) ^ 2) - (1 / 2 : ℝ) / ((h : ℝ) ^ 4) =
        ((h : ℝ) ^ 2 - 2) / (4 * (h : ℝ) ^ 4) := by
    field_simp [hH_pos.ne']; ring
  rw [heq]
  exact div_pos (by nlinarith) (by positivity)

private lemma log_subinterval_le_potential {n k : ℕ} (hk : 3 ≤ k) (P : NorthEastPath n)
    (hP : P.AvoidsCollinear k) :
    ∀ L : ℕ, ∀ {u : ℕ}, 1 ≤ L → u + L ≤ n →
      Real.log (L : ℝ) ≤
        (1 / 2 - |P.intervalDensity u L - 1 / 2|) /
          (Real.exp 1 *
            (1 / (4 * ((k - 1 : ℕ) : ℝ) ^ 2) - (1 / 2 : ℝ) / (((k - 1 : ℕ) : ℝ) ^ 4))) +
          4 * Real.log ((k - 1 : ℕ) : ℝ) := by
  set h : ℕ := k - 1
  have hh : 2 ≤ h := by omega
  set γ : ℝ := 1 / (4 * (h : ℝ) ^ 2) - (1 / 2 : ℝ) / ((h : ℝ) ^ 4)
  have hγ_pos : 0 < γ := gamma_pos_of_two_le hh
  have heγ_pos : 0 < Real.exp 1 * γ := mul_pos (Real.exp_pos 1) hγ_pos
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro u hL1 huL
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
    rcases le_or_gt L (h ^ 4) with hL_stop | hL_cont
    · have hα_Icc := P.intervalDensity_mem_Icc huL hL1
      have hpot_nonneg :
          0 ≤ (1 / 2 - |P.intervalDensity u L - 1 / 2|) / (Real.exp 1 * γ) := by
        refine div_nonneg ?_ heγ_pos.le
        rw [sub_nonneg, abs_le]
        exact ⟨by linarith [hα_Icc.1], by linarith [hα_Icc.2]⟩
      have hlog_le : Real.log (L : ℝ) ≤ 4 * Real.log (h : ℝ) := by
        have hcast : (L : ℝ) ≤ (h : ℝ) ^ 4 := by exact_mod_cast hL_stop
        calc
          Real.log (L : ℝ) ≤ Real.log ((h : ℝ) ^ 4) := Real.log_le_log hL_pos hcast
          _ = 4 * Real.log (h : ℝ) := by simp [Real.log_pow]
      linarith
    · have h2h_lt : 2 * h < L := by
        have : 4 ≤ h ^ 2 := by nlinarith
        have : 8 ≤ h ^ 3 := by nlinarith
        have : 2 * h < h ^ 4 := by nlinarith
        omega
      have hL_4h2 : 4 * (h : ℝ) ^ 2 ≤ (L : ℝ) := by
        have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        have hh_sq : 4 ≤ (h : ℝ) ^ 2 := by nlinarith
        have hh4 : 4 * (h : ℝ) ^ 2 ≤ (h : ℝ) ^ 4 := by
          calc
            4 * (h : ℝ) ^ 2 ≤ (h : ℝ) ^ 2 * (h : ℝ) ^ 2 := by nlinarith
            _ = (h : ℝ) ^ 4 := by ring
        have hL_gt : ((h : ℝ) ^ 4) < (L : ℝ) := by exact_mod_cast hL_cont
        linarith
      have hα_mem : P.intervalDensity u L ∈ centralDensityRange h :=
        intervalDensity_mem_centralDensityRange_of_gt (by omega) P hP huL h2h_lt
      rcases exists_proper_subinterval_density_increment_same_side (by omega) P hP huL hL_4h2
          hα_mem with ⟨u', L', _hu', hu'L', hL'0, hL'lt, hside, hinc⟩
      have hL'_pos : (0 : ℝ) < (L' : ℝ) := Nat.cast_pos.mpr hL'0
      set η : ℝ := |P.intervalDensity u' L' - P.intervalDensity u L|
      have hγ_le : γ ≤ ((L' : ℝ) / (L : ℝ)) * η := by
        have hL_gt : ((h : ℝ) ^ 4) < (L : ℝ) := by exact_mod_cast hL_cont
        have hh4_pos : (0 : ℝ) < (h : ℝ) ^ 4 := by
          have : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        have hhalf_le : (1 / 2 : ℝ) / (L : ℝ) ≤ (1 / 2 : ℝ) / ((h : ℝ) ^ 4) :=
          div_le_div_of_nonneg_left (by positivity) hh4_pos hL_gt.le
        dsimp only [γ]; linarith
      have hη_pos : 0 < η :=
        pos_of_mul_pos_right (lt_of_lt_of_le hγ_pos hγ_le) (div_pos hL'_pos hL_pos).le
      have hratio_le : (L : ℝ) / (L' : ℝ) ≤ η / γ := by
        rw [div_le_div_iff₀ hL'_pos hγ_pos]
        have hmul := mul_le_mul_of_nonneg_right hγ_le hL_pos.le
        have hrhs : ((L' : ℝ) / (L : ℝ)) * η * (L : ℝ) = η * (L' : ℝ) := by
          field_simp [hL_pos.ne']
        linarith
      have hlog_step : Real.log (L : ℝ) - Real.log (L' : ℝ) ≤ η / (Real.exp 1 * γ) := by
        calc
          Real.log (L : ℝ) - Real.log (L' : ℝ)
            = Real.log ((L : ℝ) / (L' : ℝ)) := (Real.log_div hL_pos.ne' hL'_pos.ne').symm
          _ ≤ Real.log (η / γ) := Real.log_le_log (div_pos hL_pos hL'_pos) hratio_le
          _ ≤ (η / γ) / Real.exp 1 := log_le_div_exp_one (div_pos hη_pos hγ_pos)
          _ = η / (Real.exp 1 * γ) := by rw [div_div, mul_comm]
      have hih := ih L' hL'lt hL'0 (hu'L'.trans huL)
      have hpot_step :
          η / (Real.exp 1 * γ) +
              (1 / 2 - |P.intervalDensity u' L' - 1 / 2|) / (Real.exp 1 * γ) =
            (1 / 2 - |P.intervalDensity u L - 1 / 2|) / (Real.exp 1 * γ) := by
        rw [← add_div, hside]
        congr 1
        dsimp only [η]
        ring
      linarith

/-- Quantitative upper bound on the move count `n ≥ 1` of any north-east lattice path avoiding
`k` collinear vertices (`k ≥ 3`). -/
theorem log_length_le_of_avoidsCollinear {n k : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (P : NorthEastPath n) (hP : P.AvoidsCollinear k) :
    Real.log (n : ℝ) ≤
      1 / (2 * Real.exp 1 *
        (1 / (4 * ((k - 1 : ℕ) : ℝ) ^ 2) - (1 / 2 : ℝ) / (((k - 1 : ℕ) : ℝ) ^ 4))) +
        4 * Real.log ((k - 1 : ℕ) : ℝ) := by
  let γ : ℝ := 1 / (4 * ((k - 1 : ℕ) : ℝ) ^ 2) - (1 / 2 : ℝ) / (((k - 1 : ℕ) : ℝ) ^ 4)
  have hγ_pos : 0 < γ := gamma_pos_of_two_le (by omega)
  have heγ_pos : 0 < Real.exp 1 * γ := mul_pos (Real.exp_pos 1) hγ_pos
  have hpot := log_subinterval_le_potential hk P hP n (u := 0) hn (by omega)
  have hle :
      (1 / 2 - |P.intervalDensity 0 n - 1 / 2|) / (Real.exp 1 * γ) ≤
        1 / (2 * Real.exp 1 * γ) := by
    have hnum : 1 / 2 - |P.intervalDensity 0 n - 1 / 2| ≤ 1 / 2 :=
      sub_le_self _ (abs_nonneg _)
    calc
      (1 / 2 - |P.intervalDensity 0 n - 1 / 2|) / (Real.exp 1 * γ)
        ≤ (1 / 2 : ℝ) / (Real.exp 1 * γ) := div_le_div_of_nonneg_right hnum heγ_pos.le
      _ = 1 / (2 * Real.exp 1 * γ) := by field_simp [heγ_pos.ne']
  exact hpot.trans (by dsimp only [γ] at hle; linarith)

/-- For every `k ≥ 2`, the set `validMoveCounts k` of achievable move counts of `k`-collinear
avoiding north-east lattice paths is bounded above. -/
theorem bddAbove_validMoveCounts {k : ℕ} (hk : 2 ≤ k) : BddAbove (validMoveCounts k) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · refine ⟨0, fun n hn ↦ ?_⟩
    rcases mem_validMoveCounts_iff.mp hn with ⟨P, hP⟩
    by_contra hpos
    exact P.not_avoidsCollinear_two_of_pos (by omega) hP
  · let B : ℝ :=
      1 / (2 * Real.exp 1 *
        (1 / (4 * ((k - 1 : ℕ) : ℝ) ^ 2) - (1 / 2 : ℝ) / (((k - 1 : ℕ) : ℝ) ^ 4))) +
        4 * Real.log ((k - 1 : ℕ) : ℝ)
    refine ⟨Nat.floor (Real.exp B), fun n hn ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Nat.zero_le _
    · rcases mem_validMoveCounts_iff.mp hn with ⟨P, hP⟩
      exact Nat.le_floor (Real.le_exp_of_log_le
        (log_length_le_of_avoidsCollinear hk3 (by omega) P hP))

/-- For every `k ≥ 2`, `maxNoCollinearMoves k` is the greatest element of `validMoveCounts k`. -/
theorem isGreatest_maxNoCollinearMoves {k : ℕ} (hk : 2 ≤ k) :
    IsGreatest (validMoveCounts k) (maxNoCollinearMoves k) := by
  rw [maxNoCollinearMoves_def]
  have hne : (validMoveCounts k).Nonempty := ⟨0, zero_mem_validMoveCounts hk⟩
  have hbdd : BddAbove (validMoveCounts k) := bddAbove_validMoveCounts hk
  exact ⟨Nat.sSup_mem hne hbdd, fun n hn ↦ le_csSup hbdd hn⟩

/-- No north-east lattice path of positive length avoids `2` collinear vertices, so `A(2) = 0`. -/
@[simp]
theorem maxNoCollinearMoves_two : maxNoCollinearMoves 2 = 0 := by
  rcases mem_validMoveCounts_iff.mp (isGreatest_maxNoCollinearMoves (le_refl 2)).1 with ⟨P, hP⟩
  by_contra hne
  exact P.not_avoidsCollinear_two_of_pos (by omega) hP

/-- For every `k ≥ 3`, the extremal move count satisfies `2 ≤ A(k)`. -/
theorem two_le_maxNoCollinearMoves {k : ℕ} (hk : 3 ≤ k) : 2 ≤ maxNoCollinearMoves k :=
  (isGreatest_maxNoCollinearMoves (by omega)).2 (two_mem_validMoveCounts hk)

/-- Explicit non-asymptotic upper bound on `log A(k)` for all `k ≥ 3`:
`log A(k) ≤ (2 / e + 8 / (k - 1)) (k - 1)^2`. -/
theorem log_maxNoCollinearMoves_le_explicit {k : ℕ} (hk : 3 ≤ k) :
    Real.log (maxNoCollinearMoves k : ℝ) ≤
      (2 / Real.exp 1 + 8 / ((k : ℝ) - 1)) * ((k : ℝ) - 1) ^ 2 := by
  have hk2 : 2 ≤ k := by omega
  rcases mem_validMoveCounts_iff.mp (isGreatest_maxNoCollinearMoves hk2).1 with ⟨P, hP⟩
  have h2 := two_le_maxNoCollinearMoves hk
  have hraw := log_length_le_of_avoidsCollinear hk (by omega) P hP
  set H : ℝ := (k : ℝ) - 1
  have hH_eq : ((k - 1 : ℕ) : ℝ) = H := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hH_eq] at hraw
  have hH2 : (2 : ℝ) ≤ H := by
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [H]; linarith
  have hH_pos : (0 : ℝ) < H := by linarith
  have hH_sq_sub_pos : (0 : ℝ) < H ^ 2 - 2 := by nlinarith
  have he_ge1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hterm1 :
      1 / (2 * Real.exp 1 * (1 / (4 * H ^ 2) - (1 / 2 : ℝ) / H ^ 4)) ≤
        (2 / Real.exp 1 + 4 / H) * H ^ 2 := by
    have hden : 1 / (4 * H ^ 2) - (1 / 2 : ℝ) / H ^ 4 = (H ^ 2 - 2) / (4 * H ^ 4) := by
      field_simp [hH_pos.ne']; ring
    have hsimp :
        1 / (2 * Real.exp 1 * (1 / (4 * H ^ 2) - (1 / 2 : ℝ) / H ^ 4)) =
          (2 * H ^ 4) / (Real.exp 1 * (H ^ 2 - 2)) := by
      rw [hden]
      field_simp [he_pos.ne', hH_pos.ne', hH_sq_sub_pos.ne']
      ring
    rw [hsimp, div_le_iff₀ (mul_pos he_pos hH_sq_sub_pos)]
    have hstep1 : 2 * H ^ 4 ≤ (2 * H ^ 2 + 4 * H) * (H ^ 2 - 2) := by
      have hfac :
          (2 * H ^ 2 + 4 * H) * (H ^ 2 - 2) - 2 * H ^ 4 = 4 * H * (H - 2) * (H + 1) := by ring
      have hnonneg : 0 ≤ 4 * H * (H - 2) * (H + 1) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
      linarith
    have hstep2 : 2 * H ^ 2 + 4 * H ≤ (2 / Real.exp 1 + 4 / H) * H ^ 2 * Real.exp 1 := by
      have hexp :
          (2 / Real.exp 1 + 4 / H) * H ^ 2 * Real.exp 1 = 2 * H ^ 2 + 4 * H * Real.exp 1 := by
        field_simp [he_pos.ne', hH_pos.ne']
      rw [hexp]; nlinarith
    calc
      2 * H ^ 4 ≤ (2 * H ^ 2 + 4 * H) * (H ^ 2 - 2) := hstep1
      _ ≤ ((2 / Real.exp 1 + 4 / H) * H ^ 2 * Real.exp 1) * (H ^ 2 - 2) :=
        mul_le_mul_of_nonneg_right hstep2 hH_sq_sub_pos.le
      _ = (2 / Real.exp 1 + 4 / H) * H ^ 2 * (Real.exp 1 * (H ^ 2 - 2)) := by ring
  have hterm2 : 4 * Real.log H ≤ (4 / H) * H ^ 2 := by
    have hlog : Real.log H ≤ H := Real.log_le_self hH_pos.le
    have h4H : (4 / H) * H ^ 2 = 4 * H := by field_simp [hH_pos.ne']
    rw [h4H]; linarith
  calc
    Real.log (maxNoCollinearMoves k : ℝ)
      ≤ 1 / (2 * Real.exp 1 * (1 / (4 * H ^ 2) - (1 / 2 : ℝ) / H ^ 4)) + 4 * Real.log H := hraw
    _ ≤ (2 / Real.exp 1 + 4 / H) * H ^ 2 + (4 / H) * H ^ 2 := add_le_add hterm1 hterm2
    _ = (2 / Real.exp 1 + 8 / H) * H ^ 2 := by ring

private lemma eight_div_sub_one_le {c : ℝ} (hc : 0 < c) {k : ℕ}
    (hk : Nat.floor (8 / c) + 3 ≤ k) :
    0 < 8 / ((k : ℝ) - 1) ∧ 8 / ((k : ℝ) - 1) ≤ c := by
  have hlt : 8 / c < (k : ℝ) - 1 := by
    have hfl : 8 / c < (Nat.floor (8 / c) : ℝ) + 1 := Nat.lt_floor_add_one (8 / c)
    have hk_real : ((Nat.floor (8 / c) + 3 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    push_cast at hk_real
    linarith
  have hH_pos : 0 < (k : ℝ) - 1 := lt_trans (by positivity) hlt
  refine ⟨div_pos (by positivity) hH_pos, (div_le_iff₀ hH_pos).mpr ?_⟩
  have hmul := mul_lt_mul_of_pos_right hlt hc
  rw [div_mul_cancel₀ 8 hc.ne'] at hmul
  linarith

/-- Asymptotic upper bound (`ε`-formulation): for every `ε > 0`, eventually for sufficiently
large `k`, `log A(k) ≤ (2 / e + ε) (k - 1)^2`. -/
theorem eventually_log_maxNoCollinearMoves_le :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
      Real.log (maxNoCollinearMoves k : ℝ) ≤ (2 / Real.exp 1 + ε) * ((k : ℝ) - 1) ^ 2 := by
  intro ε hε
  refine Filter.eventually_atTop.mpr ⟨Nat.floor (8 / ε) + 3, fun k hk ↦ ?_⟩
  have herr := (eight_div_sub_one_le hε hk).2
  exact (log_maxNoCollinearMoves_le_explicit (by omega)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

/-- Asymptotic upper bound (`o(1)`-formulation): there exists an error term `err = o(1)` as
`k → ∞` such that `log A(k) ≤ (2 / e + err k) (k - 1)^2` for all sufficiently large `k`. -/
theorem exists_isLittleO_log_maxNoCollinearMoves_le :
    ∃ err : ℕ → ℝ, Asymptotics.IsLittleO Filter.atTop err (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        Real.log (maxNoCollinearMoves k : ℝ) ≤
          (2 / Real.exp 1 + err k) * ((k : ℝ) - 1) ^ 2 := by
  refine ⟨fun k : ℕ ↦ 8 / ((k : ℝ) - 1), ?_,
    Filter.eventually_atTop.mpr ⟨3, fun k hk ↦ log_maxNoCollinearMoves_le_explicit hk⟩⟩
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  refine Filter.eventually_atTop.mpr ⟨Nat.floor (8 / c) + 3, fun k hk ↦ ?_⟩
  rcases eight_div_sub_one_le hc hk with ⟨hpos, hle⟩
  rw [Real.norm_eq_abs, abs_of_pos hpos, norm_one, mul_one]
  exact hle

end Papers.arxiv_2607_02832
