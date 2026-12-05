module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shisheng Li, "Asymptotics of the Tchoukaillon array and a conjecture of Beluhov",
arXiv:2608.17517v1, https://arxiv.org/abs/2608.17517. Original paper copyright (c) 2026
Shisheng Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2608_17517.Wallis
public import Papers.arxiv_2608_17517.Widths

/-!
# One-Cell Width Tracking and Square-Root Complexity of the Locating Algorithm

Formalization of the one-cell tracking theorem (§5) and the `Θ(√M)` complexity of the locating
algorithm (§1.4 & §2) in Shisheng Li, *Asymptotics of the Tchoukaillon array and a conjecture of
Beluhov* (`tchoukaillon.tex`, lines 235–245, 471–487, and
929–961):

1. **One-cell tracking (§5)**: rewriting the nearest-integer width recurrence around the error-free
   profile `tchoukaillonProfileR` and `tchoukaillonProfileS`, inductive proof of
   `|R_m - \bar R_m| < 1` and `|S_m - \bar S_m| < 1` for all `m ≥ 1`, integer-bracketing
   corollaries (`R_m ∈ {⌊\bar R_m⌋₊, ⌈\bar R_m⌉₊}` and exactness when `\bar R_m` is an integer),
   and same for `S_m`.
2. **Complexity of locating an integer (§1.4 & §2)**: quadratic lower bound `M ≥ R_3^2` from
   level `m = 3` when `22 ≤ i + j + 1`, yielding `N = Θ(√M)` and
   `tchoukaillonLocateSteps M = Θ(√M)` independently of the main asymptotic theorem.

## Main declarations

- `tchoukaillonWidthR_eq_round_profile`, `tchoukaillonWidthS_eq_round_profile`: nearest-integer
  recurrence centered at the smooth Wallis profile.
- `tchoukaillonWidthR_one_sub_profile`, `abs_tchoukaillonWidthS_one_sub_profile_le`,
  `abs_tchoukaillonWidthR_sub_profile_lt`, `abs_tchoukaillonWidthS_sub_profile_lt`: one-cell
  tracking bounds `|R_m - \bar R_m| < 1` and `|S_m - \bar S_m| < 1`.
- `tchoukaillonWidthR_eq_floor_or_ceil`, `tchoukaillonWidthS_eq_floor_or_ceil`,
  `tchoukaillonWidthR_eq_of_profile_eq_nat`, `tchoukaillonWidthS_eq_of_profile_eq_nat`:
  integer bracketing and exactness when the profile is integral.
- `tchoukaillonWidthR_three_gt`, `seven_le_tchoukaillonWidthR_three`,
  `sq_widthR_three_le_tchoukaillon`, `add_one_le_sqrt_tchoukaillon_of_ge`,
  `sqrt_tchoukaillon_le_add_one`, `add_one_le_mul_sqrt_tchoukaillon`,
  `tchoukaillonLocate_add_one_bounds`, `tchoukaillonLocateSteps_bounds`,
  `isTheta_tchoukaillonLocate_add_one_sqrt`, `isTheta_tchoukaillonLocateSteps_sqrt`,
  `isTheta_add_one_tchoukaillon_sqrt`: quadratic lower bound from `m = 3` and `Θ(√M)` complexity
  of `tchoukaillonLocate`.

## Source correspondence

- §5 (, `\eqref{eq:onecell}`, `\eqref{eq:strayround}`, lines 929–961):
  `tchoukaillonWidthR_eq_round_profile`, `tchoukaillonWidthS_eq_round_profile`,
  `tchoukaillonWidthR_one_sub_profile`, `abs_tchoukaillonWidthS_one_sub_profile_le`,
  `abs_tchoukaillonWidthR_sub_profile_lt`, `abs_tchoukaillonWidthS_sub_profile_lt`,
  `tchoukaillonWidthR_eq_floor_or_ceil`, `tchoukaillonWidthS_eq_floor_or_ceil`,
  `tchoukaillonWidthR_eq_of_profile_eq_nat`, `tchoukaillonWidthS_eq_of_profile_eq_nat`.
- §1.4 & §2 (, lines 235–245 and 471–487):
  `tchoukaillonWidthR_three_gt`, `seven_le_tchoukaillonWidthR_three`,
  `sq_widthR_three_le_tchoukaillon`, `add_one_le_sqrt_tchoukaillon_of_ge`,
  `sqrt_tchoukaillon_le_add_one`, `add_one_le_mul_sqrt_tchoukaillon`,
  `tchoukaillonLocate_add_one_bounds`, `tchoukaillonLocateSteps_bounds`,
  `isTheta_tchoukaillonLocate_add_one_sqrt`, `isTheta_tchoukaillonLocateSteps_sqrt`,
  `isTheta_add_one_tchoukaillon_sqrt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17517

open scoped BigOperators Asymptotics

/-! ### §5 One-cell tracking -/

/-- Re-centered nearest-integer recurrence for `tchoukaillonWidthR` around
`tchoukaillonProfileR`:
`R_m = ⌊\bar R_m + (∑_{r = 1}^{m - 1} (S_r - \bar S_r)) / (2 m - 1) + 1 / 2⌋` for `1 ≤ m`. -/
theorem tchoukaillonWidthR_eq_round_profile {i j m : ℕ} (hm : 1 ≤ m) :
    (tchoukaillonWidthR i j m : ℤ) =
      ⌊tchoukaillonProfileR i j m +
          (∑ r ∈ Finset.Icc 1 (m - 1),
            ((tchoukaillonWidthS i j r : ℝ) - tchoukaillonProfileS i j r)) /
            (2 * (m : ℝ) - 1) +
          1 / 2⌋ := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hden : (2 * (m : ℝ) - 1) ≠ 0 := by linarith
  have hsys := tchoukaillonProfileR_eq_sum (i := i) (j := j) hm
  have harg :
      (((i + j + 1 : ℕ) : ℝ) + ∑ r ∈ Finset.Icc 1 (m - 1), (tchoukaillonWidthS i j r : ℝ)) /
          (2 * (m : ℝ) - 1) =
        tchoukaillonProfileR i j m +
          (∑ r ∈ Finset.Icc 1 (m - 1),
            ((tchoukaillonWidthS i j r : ℝ) - tchoukaillonProfileS i j r)) /
            (2 * (m : ℝ) - 1) := by
    rw [Finset.sum_sub_distrib]
    field_simp [hden]
    linarith
  rw [tchoukaillonWidthR_eq_round hm, harg]

/-- Re-centered nearest-integer recurrence for `tchoukaillonWidthS` around
`tchoukaillonProfileS`:
`S_m = ⌊\bar S_m + (∑_{r = 1}^m (R_r - \bar R_r)) / (2 m) + 1 / 2⌋` for `1 ≤ m`. -/
theorem tchoukaillonWidthS_eq_round_profile {i j m : ℕ} (hm : 1 ≤ m) :
    (tchoukaillonWidthS i j m : ℤ) =
      ⌊tchoukaillonProfileS i j m +
          (∑ r ∈ Finset.Icc 1 m,
            ((tchoukaillonWidthR i j r : ℝ) - tchoukaillonProfileR i j r)) /
            (2 * (m : ℝ)) +
          1 / 2⌋ := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hden : (2 * (m : ℝ)) ≠ 0 := by linarith
  have hsys := tchoukaillonProfileS_eq_sum (i := i) (j := j) hm
  have harg :
      ((i : ℝ) + ∑ r ∈ Finset.Icc 1 m, (tchoukaillonWidthR i j r : ℝ)) / (2 * (m : ℝ)) =
        tchoukaillonProfileS i j m +
          (∑ r ∈ Finset.Icc 1 m,
            ((tchoukaillonWidthR i j r : ℝ) - tchoukaillonProfileR i j r)) /
            (2 * (m : ℝ)) := by
    rw [Finset.sum_sub_distrib]
    field_simp [hden]
    linarith
  rw [tchoukaillonWidthS_eq_round hm, harg]

private lemma abs_floor_add_half_sub_le (x : ℝ) : |(⌊x + 1 / 2⌋ : ℝ) - x| ≤ 1 / 2 := by
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

private lemma abs_floor_add_half_sub_lt_of_abs_lt {a δ : ℝ} (hδ : |δ| < 1 / 2) :
    |(⌊a + δ + 1 / 2⌋ : ℝ) - a| < 1 := by
  have hfl := abs_floor_add_half_sub_le (a + δ)
  have htri : |(⌊a + δ + 1 / 2⌋ : ℝ) - a| ≤ |(⌊a + δ + 1 / 2⌋ : ℝ) - (a + δ)| + |δ| := by
    simpa [sub_eq_add_neg, add_assoc] using abs_add_le ((⌊a + δ + 1 / 2⌋ : ℝ) - (a + δ)) δ
  linarith

/-- Base discrepancy at level `1`: `R_1 - \bar R_1 = 0`. -/
theorem tchoukaillonWidthR_one_sub_profile (i j : ℕ) :
    (tchoukaillonWidthR i j 1 : ℝ) - tchoukaillonProfileR i j 1 = 0 := by
  rw [tchoukaillonWidthR_one, tchoukaillonProfileR_one, sub_self]

/-- Sharp base discrepancy at level `1` on the `S`-side: `|S_1 - \bar S_1| ≤ 1 / 2`. -/
theorem abs_tchoukaillonWidthS_one_sub_profile_le (i j : ℕ) :
    |(tchoukaillonWidthS i j 1 : ℝ) - tchoukaillonProfileS i j 1| ≤ 1 / 2 := by
  have hS := congrArg (Int.cast (R := ℝ)) (tchoukaillonWidthS_eq_round_profile (i := i) (j := j)
    (m := 1) le_rfl)
  simp only [Finset.Icc_self, Finset.sum_singleton, tchoukaillonWidthR_one_sub_profile, zero_div,
    add_zero, Int.cast_natCast] at hS
  rw [hS]
  exact abs_floor_add_half_sub_le (tchoukaillonProfileS i j 1)

private lemma tracking_strong (i j : ℕ) :
    ∀ m : ℕ, 1 ≤ m →
      |(tchoukaillonWidthR i j m : ℝ) - tchoukaillonProfileR i j m| < 1 ∧
        |(tchoukaillonWidthS i j m : ℝ) - tchoukaillonProfileS i j m| < 1 := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hR : |(tchoukaillonWidthR i j m : ℝ) - tchoukaillonProfileR i j m| < 1 := by
      rcases eq_or_lt_of_le hm with rfl | hm2
      · rw [tchoukaillonWidthR_one_sub_profile, abs_zero]
        exact zero_lt_one
      · have hne : (Finset.Icc 1 (m - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        have hsum_lt :
            ∑ r ∈ Finset.Icc 1 (m - 1),
              |(tchoukaillonWidthS i j r : ℝ) - tchoukaillonProfileS i j r| <
              ∑ _r ∈ Finset.Icc 1 (m - 1), (1 : ℝ) := by
          refine Finset.sum_lt_sum_of_nonempty hne fun r hr ↦ ?_
          rw [Finset.mem_Icc] at hr
          exact (ih r (by omega) hr.1).2
        rw [Finset.sum_const, Nat.card_Icc, show m - 1 + 1 - 1 = m - 1 by omega, nsmul_eq_mul,
          mul_one] at hsum_lt
        have habs_sum :
            |∑ r ∈ Finset.Icc 1 (m - 1),
              ((tchoukaillonWidthS i j r : ℝ) - tchoukaillonProfileS i j r)| <
              ((m - 1 : ℕ) : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans_lt hsum_lt
        have hm2_r : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
        have hden : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
        have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hshift_lt :
            |(∑ r ∈ Finset.Icc 1 (m - 1),
                ((tchoukaillonWidthS i j r : ℝ) - tchoukaillonProfileS i j r)) /
              (2 * (m : ℝ) - 1)| < 1 / 2 := by
          rw [abs_div, abs_of_pos hden, div_lt_iff₀ hden]
          rw [hm1_cast] at habs_sum
          linarith
        have hreq := congrArg (Int.cast (R := ℝ))
          (tchoukaillonWidthR_eq_round_profile (i := i) (j := j) hm)
        rw [Int.cast_natCast] at hreq
        rw [hreq]
        exact abs_floor_add_half_sub_lt_of_abs_lt hshift_lt
    have hS : |(tchoukaillonWidthS i j m : ℝ) - tchoukaillonProfileS i j m| < 1 := by
      have hne : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
      have hsum_lt :
          ∑ r ∈ Finset.Icc 1 m, |(tchoukaillonWidthR i j r : ℝ) - tchoukaillonProfileR i j r| <
            ∑ _r ∈ Finset.Icc 1 m, (1 : ℝ) := by
        refine Finset.sum_lt_sum_of_nonempty hne fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · exact hR
        · exact (ih r hlt hr.1).1
      rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul,
        mul_one] at hsum_lt
      have habs_sum :
          |∑ r ∈ Finset.Icc 1 m,
            ((tchoukaillonWidthR i j r : ℝ) - tchoukaillonProfileR i j r)| < (m : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans_lt hsum_lt
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hden : (0 : ℝ) < 2 * (m : ℝ) := by linarith
      have hshift_lt :
          |(∑ r ∈ Finset.Icc 1 m,
              ((tchoukaillonWidthR i j r : ℝ) - tchoukaillonProfileR i j r)) /
            (2 * (m : ℝ))| < 1 / 2 := by
        rw [abs_div, abs_of_pos hden, div_lt_iff₀ hden]
        linarith
      have hseq := congrArg (Int.cast (R := ℝ))
        (tchoukaillonWidthS_eq_round_profile (i := i) (j := j) hm)
      rw [Int.cast_natCast] at hseq
      rw [hseq]
      exact abs_floor_add_half_sub_lt_of_abs_lt hshift_lt
    exact ⟨hR, hS⟩

/-- One-cell tracking on the `R`-side: for every cell `(i, j)` and every level `m ≥ 1`,
`|R_m - \bar R_m| < 1`. -/
theorem abs_tchoukaillonWidthR_sub_profile_lt {i j m : ℕ} (hm : 1 ≤ m) :
    |(tchoukaillonWidthR i j m : ℝ) - tchoukaillonProfileR i j m| < 1 :=
  (tracking_strong i j m hm).1

/-- One-cell tracking on the `S`-side: for every cell `(i, j)` and every level `m ≥ 1`,
`|S_m - \bar S_m| < 1`. -/
theorem abs_tchoukaillonWidthS_sub_profile_lt {i j m : ℕ} (hm : 1 ≤ m) :
    |(tchoukaillonWidthS i j m : ℝ) - tchoukaillonProfileS i j m| < 1 :=
  (tracking_strong i j m hm).2

/-- Positivity of the smooth profile `\bar R_m` for every `m ≥ 1`. -/
theorem tchoukaillonProfileR_pos {i j m : ℕ} (hm : 1 ≤ m) :
    0 < tchoukaillonProfileR i j m := by
  rw [tchoukaillonProfileR_def]
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hc : 0 < Real.centralBinomHalf (m - 1) := Real.centralBinomHalf_pos (m - 1)
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  have hw : 0 < wallisModeW m := wallisModeW_pos hm
  positivity

/-- Positivity of the smooth profile `\bar S_m` for every `m ≥ 1`. -/
theorem tchoukaillonProfileS_pos {i j m : ℕ} (hm : 1 ≤ m) :
    0 < tchoukaillonProfileS i j m := by
  rw [tchoukaillonProfileS_def]
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hc : 0 < Real.centralBinomHalf m := Real.centralBinomHalf_pos m
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  have hw : 0 < wallisModeW m := wallisModeW_pos hm
  positivity

private lemma nat_eq_floor_or_ceil_of_abs_sub_lt {n : ℕ} {x : ℝ} (hn : 1 ≤ n) (hx : 0 ≤ x)
    (habs : |(n : ℝ) - x| < 1) : n = ⌊x⌋₊ ∨ n = ⌈x⌉₊ := by
  rw [abs_lt] at habs
  rcases le_or_gt (n : ℝ) x with hnx | hxn
  · left
    exact ((Nat.floor_eq_iff hx).mpr ⟨hnx, by linarith⟩).symm
  · right
    have hn_pos : 0 < n := hn
    have hpred : ((n - 1 : ℕ) : ℝ) < x := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      linarith
    exact ((Nat.ceil_eq_iff hn_pos.ne').mpr ⟨hpred, hxn.le⟩).symm

/-- Each true width `R_m` (`m ≥ 1`) is one of the two integers `⌊\bar R_m⌋₊` or `⌈\bar R_m⌉₊`
bracketing its Wallis prediction. -/
theorem tchoukaillonWidthR_eq_floor_or_ceil {i j m : ℕ} (hm : 1 ≤ m) :
    tchoukaillonWidthR i j m = ⌊tchoukaillonProfileR i j m⌋₊ ∨
      tchoukaillonWidthR i j m = ⌈tchoukaillonProfileR i j m⌉₊ :=
  nat_eq_floor_or_ceil_of_abs_sub_lt (one_le_tchoukaillonWidthR i j m)
    (tchoukaillonProfileR_pos hm).le (abs_tchoukaillonWidthR_sub_profile_lt hm)

/-- Each true width `S_m` (`m ≥ 1`) is one of the two integers `⌊\bar S_m⌋₊` or `⌈\bar S_m⌉₊`
bracketing its Wallis prediction. -/
theorem tchoukaillonWidthS_eq_floor_or_ceil {i j m : ℕ} (hm : 1 ≤ m) :
    tchoukaillonWidthS i j m = ⌊tchoukaillonProfileS i j m⌋₊ ∨
      tchoukaillonWidthS i j m = ⌈tchoukaillonProfileS i j m⌉₊ :=
  nat_eq_floor_or_ceil_of_abs_sub_lt (one_le_tchoukaillonWidthS i j m)
    (tchoukaillonProfileS_pos hm).le (abs_tchoukaillonWidthS_sub_profile_lt hm)

/-- Whenever the smooth profile `\bar R_m` (`m ≥ 1`) equals an integer `k : ℕ`, the true width
`R_m` equals `k`. -/
theorem tchoukaillonWidthR_eq_of_profile_eq_nat {i j m k : ℕ} (hm : 1 ≤ m)
    (hk : tchoukaillonProfileR i j m = (k : ℝ)) : tchoukaillonWidthR i j m = k := by
  have habs := abs_tchoukaillonWidthR_sub_profile_lt (i := i) (j := j) hm
  rw [hk, abs_lt] at habs
  have h1 : (k : ℤ) - 1 < (tchoukaillonWidthR i j m : ℤ) := by exact_mod_cast (by linarith :
    (k : ℝ) - 1 < (tchoukaillonWidthR i j m : ℝ))
  have h2 : (tchoukaillonWidthR i j m : ℤ) < (k : ℤ) + 1 := by exact_mod_cast (by linarith :
    (tchoukaillonWidthR i j m : ℝ) < (k : ℝ) + 1)
  omega

/-- Whenever the smooth profile `\bar S_m` (`m ≥ 1`) equals an integer `k : ℕ`, the true width
`S_m` equals `k`. -/
theorem tchoukaillonWidthS_eq_of_profile_eq_nat {i j m k : ℕ} (hm : 1 ≤ m)
    (hk : tchoukaillonProfileS i j m = (k : ℝ)) : tchoukaillonWidthS i j m = k := by
  have habs := abs_tchoukaillonWidthS_sub_profile_lt (i := i) (j := j) hm
  rw [hk, abs_lt] at habs
  have h1 : (k : ℤ) - 1 < (tchoukaillonWidthS i j m : ℤ) := by exact_mod_cast (by linarith :
    (k : ℝ) - 1 < (tchoukaillonWidthS i j m : ℝ))
  have h2 : (tchoukaillonWidthS i j m : ℤ) < (k : ℤ) + 1 := by exact_mod_cast (by linarith :
    (tchoukaillonWidthS i j m : ℝ) < (k : ℝ) + 1)
  omega

/-! ### §1.4 & §2 Complexity `Θ(√M)` of the locating algorithm -/

/-- Level-`3` width lower bound `(3 / 8) (i + j + 1) - 1 < R_3` via one-cell tracking. -/
theorem tchoukaillonWidthR_three_gt (i j : ℕ) :
    (3 : ℝ) / 8 * ((i + j + 1 : ℕ) : ℝ) - 1 < (tchoukaillonWidthR i j 3 : ℝ) := by
  have htrack := (abs_lt.mp (abs_tchoukaillonWidthR_sub_profile_lt (i := i) (j := j) (m := 3)
    (by omega))).1
  have hprof := tchoukaillonProfileR_three_ge i j
  linarith

/-- For every cell `(i, j)` with `22 ≤ i + j + 1`, the level-`3` width satisfies `7 ≤ R_3`, so the
no-skipping threshold `2 * 3 + 1 ≤ R_3` holds. -/
theorem seven_le_tchoukaillonWidthR_three {i j : ℕ} (hN : 22 ≤ i + j + 1) :
    7 ≤ tchoukaillonWidthR i j 3 := by
  have hN_r : (22 : ℝ) ≤ ((i + j + 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have hgt := tchoukaillonWidthR_three_gt i j
  have h7 : (7 : ℝ) < (tchoukaillonWidthR i j 3 : ℝ) := by linarith
  have h7_nat : (7 : ℕ) < tchoukaillonWidthR i j 3 := by exact_mod_cast h7
  omega

/-- Single-level reading at `m = 3`: for `22 ≤ i + j + 1`, `R_3^2 ≤ tchoukaillon i j`. -/
theorem sq_widthR_three_le_tchoukaillon {i j : ℕ} (hN : 22 ≤ i + j + 1) :
    tchoukaillonWidthR i j 3 ^ 2 ≤ tchoukaillon i j := by
  have hsingle := (tchoukaillon_singleLevel_bounds (i := i) (j := j) (m := 3) (by omega)
    (seven_le_tchoukaillonWidthR_three hN)).1
  have hcast : ((tchoukaillonWidthR i j 3 ^ 2 : ℕ) : ℝ) ≤ (tchoukaillon i j : ℝ) := by
    norm_num at hsingle
    push_cast
    linarith
  exact_mod_cast hcast

/-- Explicit linear-in-`√M` upper bound on `N = i + j + 1` for `22 ≤ i + j + 1` via `m = 3`:
`i + j + 1 ≤ (8 / 3) * (√(tchoukaillon i j) + 1)`. -/
theorem add_one_le_sqrt_tchoukaillon_of_ge {i j : ℕ} (hN : 22 ≤ i + j + 1) :
    ((i + j + 1 : ℕ) : ℝ) ≤ (8 : ℝ) / 3 * (Real.sqrt (tchoukaillon i j : ℝ) + 1) := by
  have hgt := tchoukaillonWidthR_three_gt i j
  have hN_r : (22 : ℝ) ≤ ((i + j + 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have hpos_lin : 0 < (3 : ℝ) / 8 * ((i + j + 1 : ℕ) : ℝ) - 1 := by linarith
  have hR_le_sqrt : (tchoukaillonWidthR i j 3 : ℝ) ≤ Real.sqrt (tchoukaillon i j : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast sq_widthR_three_le_tchoukaillon hN
  linarith

/-- Square-root lower bound `√(tchoukaillon i j) ≤ i + j + 1` for all `i, j : ℕ`. -/
theorem sqrt_tchoukaillon_le_add_one (i j : ℕ) :
    Real.sqrt (tchoukaillon i j : ℝ) ≤ ((i + j + 1 : ℕ) : ℝ) := by
  refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
  exact_mod_cast tchoukaillon_le_sq_N i j

/-- Uniform linear-in-`√M` upper bound `i + j + 1 ≤ 21 * √(tchoukaillon i j)` for all `i, j : ℕ`,
proved without invoking the main asymptotic theorem. -/
theorem add_one_le_mul_sqrt_tchoukaillon (i j : ℕ) :
    ((i + j + 1 : ℕ) : ℝ) ≤ 21 * Real.sqrt (tchoukaillon i j : ℝ) := by
  have hMpos : (1 : ℝ) ≤ (tchoukaillon i j : ℝ) := by exact_mod_cast tchoukaillon_pos i j
  have hsqrt1 : 1 ≤ Real.sqrt (tchoukaillon i j : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hMpos
  by_cases hN : 22 ≤ i + j + 1
  · have hup := add_one_le_sqrt_tchoukaillon_of_ge hN
    linarith
  · have hle : ((i + j + 1 : ℕ) : ℝ) ≤ 21 := by exact_mod_cast (by omega : i + j + 1 ≤ 21)
    linarith

/-- Two-sided `Θ(√M)` bounds for `N = i + j + 1` at the located coordinates `(i, j) = locate M`
for every `1 ≤ M`. -/
theorem tchoukaillonLocate_add_one_bounds {M : ℕ} (hM : 1 ≤ M) :
    Real.sqrt (M : ℝ) ≤
        (((tchoukaillonLocate M).1 + (tchoukaillonLocate M).2 + 1 : ℕ) : ℝ) ∧
      (((tchoukaillonLocate M).1 + (tchoukaillonLocate M).2 + 1 : ℕ) : ℝ) ≤
        21 * Real.sqrt (M : ℝ) := by
  have hval := tchoukaillon_tchoukaillonLocate hM
  have h1 := sqrt_tchoukaillon_le_add_one (tchoukaillonLocate M).1 (tchoukaillonLocate M).2
  have h2 := add_one_le_mul_sqrt_tchoukaillon (tchoukaillonLocate M).1 (tchoukaillonLocate M).2
  rw [hval] at h1 h2
  exact ⟨h1, h2⟩

/-- Two-sided `Θ(√M)` bounds on the while-loop iteration count `tchoukaillonLocateSteps M` for
every `2 ≤ M` (while `tchoukaillonLocateSteps 1 = 0`). -/
theorem tchoukaillonLocateSteps_bounds {M : ℕ} (hM : 2 ≤ M) :
    (1 / 2 : ℝ) * Real.sqrt (M : ℝ) ≤ (tchoukaillonLocateSteps M : ℝ) ∧
      (tchoukaillonLocateSteps M : ℝ) ≤ 21 * Real.sqrt (M : ℝ) := by
  have hM1 : 1 ≤ M := by omega
  have hsteps := tchoukaillonLocateSteps_eq hM1
  have hval := tchoukaillon_tchoukaillonLocate hM1
  have hN_ge2 : 2 ≤ (tchoukaillonLocate M).1 + (tchoukaillonLocate M).2 + 1 := by
    by_contra hlt
    have hi0 : (tchoukaillonLocate M).1 = 0 := by omega
    have hj0 : (tchoukaillonLocate M).2 = 0 := by omega
    rw [hi0, hj0] at hval
    have h00 : tchoukaillon 0 0 = 1 := by decide
    omega
  obtain ⟨hlow, hhigh⟩ := tchoukaillonLocate_add_one_bounds hM1
  have hN_sub :
      (((tchoukaillonLocate M).1 + (tchoukaillonLocate M).2 + 1 : ℕ) : ℝ) =
        (tchoukaillonLocateSteps M : ℝ) + 1 := by
    rw [hsteps]
    push_cast
    ring
  have hsteps_ge1 : (1 : ℝ) ≤ (tchoukaillonLocateSteps M : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ tchoukaillonLocateSteps M)
  constructor
  · linarith
  · linarith

/-- Exact asymptotic order `N = Θ(√M)` for the target order `(tchoukaillonLocate M).1 +
(tchoukaillonLocate M).2 + 1` as `M → ∞`. -/
theorem isTheta_tchoukaillonLocate_add_one_sqrt :
    (fun M : ℕ ↦ (((tchoukaillonLocate M).1 + (tchoukaillonLocate M).2 + 1 : ℕ) : ℝ))
      =Θ[Filter.atTop] (fun M : ℕ ↦ Real.sqrt (M : ℝ)) := by
  refine ⟨Asymptotics.IsBigO.of_bound 21 ?_, Asymptotics.IsBigO.of_bound 1 ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (tchoukaillonLocate_add_one_bounds hM).2
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact (tchoukaillonLocate_add_one_bounds hM).1

/-- Exact asymptotic order `Θ(√M)` for the iteration count `tchoukaillonLocateSteps M` of the
locating algorithm as `M → ∞`. -/
theorem isTheta_tchoukaillonLocateSteps_sqrt :
    (fun M : ℕ ↦ (tchoukaillonLocateSteps M : ℝ)) =Θ[Filter.atTop]
      (fun M : ℕ ↦ Real.sqrt (M : ℝ)) := by
  refine ⟨Asymptotics.IsBigO.of_bound 21 ?_, Asymptotics.IsBigO.of_bound 2 ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (tchoukaillonLocateSteps_bounds hM).2
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith [(tchoukaillonLocateSteps_bounds hM).1]

/-- Exact asymptotic order `i + j + 1 = Θ(√(tchoukaillon i j))` along `Filter.cofinite` on
`ℕ × ℕ`, proved from the `m = 3` width reading independently of the main square-root law. -/
theorem isTheta_add_one_tchoukaillon_sqrt :
    (fun p : ℕ × ℕ ↦ ((p.1 + p.2 + 1 : ℕ) : ℝ)) =Θ[Filter.cofinite]
      (fun p : ℕ × ℕ ↦ Real.sqrt (tchoukaillon p.1 p.2 : ℝ)) := by
  refine ⟨Asymptotics.IsBigO.of_bound 21 ?_, Asymptotics.IsBigO.of_bound 1 ?_⟩
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact add_one_le_mul_sqrt_tchoukaillon p.1 p.2
  · refine Filter.Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact sqrt_tchoukaillon_le_add_one p.1 p.2

end Papers.arxiv_2608_17517

end
