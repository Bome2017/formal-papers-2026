module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jannis Halbey, Daniel Deza, Max Zimmer,
Christophe Roux, Bartolomeo Stellato, and Sebastian Pokutta, "Lower Bounds for Frank-Wolfe on
Strongly Convex Sets", arXiv:2602.04378 (v1), https://arxiv.org/abs/2602.04378. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2602_04378/README.md.
-/

public import Papers.arxiv_2602_04378.BackwardMap

import Mathlib.Tactic.Positivity

/-!
# Second-Order Stable-Region Bounds for the Backward Phase-Space Map

We formalize the second-order perturbation estimates along the stable phase-space region
`s = 1 - 4 / 3 r + c r²` (`c ∈ [1, 5 / 2]`, `r ∈ (0, 1 / 10]`):

- **Second-order `X + Y` enclosures (`backwardX_add_backwardY_ge_of_stable`,
  `backwardX_add_backwardY_le_of_stable`)**: for `r ∈ [0, 1 / 10]` and `c ∈ [1, 5 / 2]` with
  `s = 1 - 4 / 3 r + c r²`, `X(r, s) + Y(r, s)` is trapped between
  `1 - 4 / 3 r + (11 / 9 - 1 / 2 c) r² - 5 r³` and `1 - 4 / 3 r + (11 / 9 - 1 / 2 c) r² + 2 r³`.
- **Invariance of the quadratic coefficient interval (`backwardQuadCoeff`,
  `backwardQuadCoeff_mem_Icc`, `exists_quadCoeff_backwardMap_of_stable`)**: for `r ∈ (0, 1 / 10]`
  and `c ∈ [1, 5 / 2]`, the backward update `(r', s') = G(r, s)` satisfies
  `s' = 1 - 4 / 3 r' + c' (r')²` with `c' = backwardQuadCoeff r s ∈ [1, 5 / 2]`, together with
  strict contraction monotonicity `s' < s` (`backwardMap_snd_lt_of_stable`).

## Main declarations

- **Stable-region `X + Y` bounds**: `Papers.arxiv_2602_04378.stable_radicand_nonneg`,
  `Papers.arxiv_2602_04378.stable_mem_backwardDomain`,
  `Papers.arxiv_2602_04378.backwardX_add_backwardY_ge_of_stable`,
  `Papers.arxiv_2602_04378.backwardX_add_backwardY_le_of_stable`.
- **Quadratic-coefficient invariance and monotonicity**:
  `Papers.arxiv_2602_04378.backwardQuadCoeff`,
  `Papers.arxiv_2602_04378.backwardQuadCoeff_def`,
  `Papers.arxiv_2602_04378.backwardMap_snd_eq_backwardQuadCoeff`,
  `Papers.arxiv_2602_04378.backwardQuadCoeff_mem_Icc`,
  `Papers.arxiv_2602_04378.exists_quadCoeff_backwardMap_of_stable`,
  `Papers.arxiv_2602_04378.stable_monotone_poly_lt`,
  `Papers.arxiv_2602_04378.backwardMap_snd_lt_of_stable`.

## Source correspondence

Anchored to `main.tex` (Section 4) and
`appendix.tex` (Appendix C):
- `\label{lem: bounds X+Y}`: `stable_radicand_nonneg`, `stable_mem_backwardDomain`,
  `backwardX_add_backwardY_ge_of_stable`, `backwardX_add_backwardY_le_of_stable`.
- `\label{lem: bounds c'}`, `\label{eq: stable trajectory 2nd order}`:
  `backwardQuadCoeff`, `backwardMap_snd_eq_backwardQuadCoeff`, `backwardQuadCoeff_mem_Icc`,
  `exists_quadCoeff_backwardMap_of_stable`.
- `\label{cor: monotone contraction rates}` (polynomial core):
  `stable_monotone_poly_lt`, `backwardMap_snd_lt_of_stable`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_04378

section StableRegionBounds

/-! ### Second-order bounds on `X + Y` along the stable quadratic family -/

private lemma stable_snd_bounds {r c : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 10))
    (hc : c ∈ Set.Icc (1 : ℝ) (5 / 2)) :
    0 ≤ 1 - 4 / 3 * r + c * r ^ 2 ∧ 1 - 4 / 3 * r + c * r ^ 2 ≤ 1 / (1 + r) := by
  rcases hr with ⟨hr0, hr10⟩
  rcases hc with ⟨hc1, hc5⟩
  have hs_nonneg : 0 ≤ 1 - 4 / 3 * r + c * r ^ 2 := by
    have hcr : 0 ≤ c * r ^ 2 := by positivity
    linarith
  refine ⟨hs_nonneg, ?_⟩
  have hr1 : 0 < 1 + r := by linarith
  rw [le_div_iff₀ hr1]
  have h_diff :
      1 - (1 - 4 / 3 * r + c * r ^ 2) * (1 + r) =
        r * (1 / 3 + (4 / 3 - c) * r - c * r ^ 2) := by ring
  have h_c_r : c * r ≤ (5 / 2) * (1 / 10) := mul_le_mul hc5 hr10 hr0 (by norm_num)
  have h_c_r2 : c * r ^ 2 ≤ (1 / 4) * (1 / 10) := by
    calc
      c * r ^ 2 = (c * r) * r := by ring
      _ ≤ (1 / 4) * (1 / 10) := mul_le_mul (by linarith) hr10 hr0 (by norm_num)
  have h_prod : 0 ≤ r * (1 / 3 + (4 / 3 - c) * r - c * r ^ 2) :=
    mul_nonneg hr0 (by linarith)
  linarith

/-- For `r ∈ [0, 1 / 10]` and `c ∈ [1, 5 / 2]`, the radicand `(1 - s²)(1 - (1 + r)² s²)` at
`s = 1 - 4 / 3 r + c r²` is non-negative. -/
theorem stable_radicand_nonneg {r c : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 10))
    (hc : c ∈ Set.Icc (1 : ℝ) (5 / 2)) :
    0 ≤ (1 - (1 - 4 / 3 * r + c * r ^ 2) ^ 2) *
      (1 - (1 + r) ^ 2 * (1 - 4 / 3 * r + c * r ^ 2) ^ 2) := by
  have ⟨hs0, hs_up⟩ := stable_snd_bounds hr hc
  have hr0 : 0 ≤ r := hr.1
  have hr1 : 0 < 1 + r := by linarith
  set s := 1 - 4 / 3 * r + c * r ^ 2
  have hmul : (1 + r) * s ≤ 1 := by
    have h' : s * (1 + r) ≤ 1 := (le_div_iff₀ hr1).mp hs_up
    linarith
  have hs_le_one : s ≤ 1 := by
    have hrs : 0 ≤ r * s := mul_nonneg hr0 hs0
    linarith
  have h1 : 0 ≤ 1 - s ^ 2 := by
    have hsq : s ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hs0 hs_le_one 2
    linarith
  have h2 : 0 ≤ 1 - (1 + r) ^ 2 * s ^ 2 := by
    have hsq : ((1 + r) * s) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
    linarith
  exact mul_nonneg h1 h2

/-- Every pair `(r, 1 - 4 / 3 r + c r²)` with `r ∈ (0, 1 / 10]` and `c ∈ [1, 5 / 2]` lies in
`backwardDomain`. -/
theorem stable_mem_backwardDomain {r c : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) (1 / 10))
    (hc : c ∈ Set.Icc (1 : ℝ) (5 / 2)) :
    (r, 1 - 4 / 3 * r + c * r ^ 2) ∈ backwardDomain := by
  have ⟨hs0, hs_up⟩ := stable_snd_bounds ⟨hr.1.le, hr.2⟩ hc
  rw [mem_backwardDomain_iff]
  exact ⟨hr.1, by linarith [hr.2], hs0, hs_up⟩

private noncomputable def stableQ (r c : ℝ) : ℝ :=
  (-307 / 27 + 65 / 9 * c - 9 / 4 * c ^ 2) +
    r * (-256 / 81 + 536 / 27 * c - 6 * c ^ 2) +
    r ^ 2 * (256 / 81 + 64 / 27 * c - 49 / 3 * c ^ 2 + 4 * c ^ 3) +
    r ^ 3 * (-256 / 27 * c + 16 / 3 * c ^ 2 + 8 / 3 * c ^ 3) +
    r ^ 4 * (32 / 3 * c ^ 2 - 20 / 3 * c ^ 3 + c ^ 4) +
    r ^ 5 * (-16 / 3 * c ^ 3 + 2 * c ^ 4) +
    r ^ 6 * c ^ 4

private lemma stable_radicand_eq_sq_add_r4_mul_stableQ (r c : ℝ) :
    (1 - (1 - 4 / 3 * r + c * r ^ 2) ^ 2) *
        (1 - (1 + r) ^ 2 * (1 - 4 / 3 * r + c * r ^ 2) ^ 2) =
      (4 / 3 * r + (19 / 9 - 5 / 2 * c) * r ^ 2) ^ 2 + r ^ 4 * stableQ r c := by
  unfold stableQ
  ring

private lemma stableQ_coeff_bounds {c : ℝ} (hc : c ∈ Set.Icc (1 : ℝ) (5 / 2)) :
    (-8 ≤ -307 / 27 + 65 / 9 * c - 9 / 4 * c ^ 2 ∧
      -307 / 27 + 65 / 9 * c - 9 / 4 * c ^ 2 ≤ -5) ∧
    (0 ≤ -256 / 81 + 536 / 27 * c - 6 * c ^ 2 ∧
      -256 / 81 + 536 / 27 * c - 6 * c ^ 2 ≤ 14) ∧
    (-31 ≤ 256 / 81 + 64 / 27 * c - 49 / 3 * c ^ 2 + 4 * c ^ 3 ∧
      256 / 81 + 64 / 27 * c - 49 / 3 * c ^ 2 + 4 * c ^ 3 ≤ 0) ∧
    (-2 ≤ -256 / 27 * c + 16 / 3 * c ^ 2 + 8 / 3 * c ^ 3 ∧
      -256 / 27 * c + 16 / 3 * c ^ 2 + 8 / 3 * c ^ 3 ≤ 52) ∧
    (0 ≤ 32 / 3 * c ^ 2 - 20 / 3 * c ^ 3 + c ^ 4 ∧
      32 / 3 * c ^ 2 - 20 / 3 * c ^ 3 + c ^ 4 ≤ 8) ∧
    (-11 ≤ -16 / 3 * c ^ 3 + 2 * c ^ 4 ∧ -16 / 3 * c ^ 3 + 2 * c ^ 4 ≤ 0) ∧
    (0 ≤ c ^ 4 ∧ c ^ 4 ≤ 40) := by
  have ha : 0 ≤ c - 1 := sub_nonneg.mpr hc.1
  have hb : 0 ≤ 5 / 2 - c := sub_nonneg.mpr hc.2
  let a := c - 1
  let b := 5 / 2 - c
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨by positivity, ?_⟩⟩
  · have h_id :
        (-307 / 27 + 65 / 9 * c - 9 / 4 * c ^ 2) - (-8) =
          173 / 243 * b ^ 2 + 787 / 243 * a * b + 269 / 972 * a ^ 2 := by ring
    have h_p : 0 ≤ 173 / 243 * b ^ 2 + 787 / 243 * a * b + 269 / 972 * a ^ 2 := by positivity
    linarith
  · have h_id :
        -5 - (-307 / 27 + 65 / 9 * c - 9 / 4 * c ^ 2) =
          (3 / 2 * c - 65 / 27) ^ 2 + 419 / 729 := by ring
    have h_p : 0 ≤ (3 / 2 * c - 65 / 27) ^ 2 := sq_nonneg _
    linarith
  · have h_id :
        -256 / 81 + 536 / 27 * c - 6 * c ^ 2 =
          3464 / 729 * b ^ 2 + 10744 / 729 * a * b + 2906 / 729 * a ^ 2 := by ring
    rw [h_id]; positivity
  · have h_id :
        14 - (-256 / 81 + 536 / 27 * c - 6 * c ^ 2) =
          6 * (c - 134 / 81) ^ 2 + 1618 / 2187 := by ring
    have h_p : 0 ≤ (c - 134 / 81) ^ 2 := sq_nonneg _
    linarith
  · have h_id :
        (256 / 81 + 64 / 27 * c - 49 / 3 * c ^ 2 + 4 * c ^ 3) - (-31) =
          15680 / 2187 * b ^ 3 + 9752 / 729 * a * b ^ 2 + 1718 / 729 * a ^ 2 * b +
            326 / 2187 * a ^ 3 := by ring
    have h_p :
        0 ≤ 15680 / 2187 * b ^ 3 + 9752 / 729 * a * b ^ 2 + 1718 / 729 * a ^ 2 * b +
          326 / 2187 * a ^ 3 := by positivity
    linarith
  · have h_id :
        -(256 / 81 + 64 / 27 * c - 49 / 3 * c ^ 2 + 4 * c ^ 3) =
          4408 / 2187 * b ^ 3 + 10336 / 729 * a * b ^ 2 + 18370 / 729 * a ^ 2 * b +
            19762 / 2187 * a ^ 3 := by ring
    have h_p :
        0 ≤ 4408 / 2187 * b ^ 3 + 10336 / 729 * a * b ^ 2 + 18370 / 729 * a ^ 2 * b +
          19762 / 2187 * a ^ 3 := by positivity
    linarith
  · have h_id :
        (-256 / 27 * c + 16 / 3 * c ^ 2 + 8 / 3 * c ^ 3) - (-2) =
          112 / 729 * b ^ 3 + 368 / 81 * a * b ^ 2 + 4256 / 243 * a ^ 2 * b +
            11512 / 729 * a ^ 3 := by ring
    have h_p :
        0 ≤ 112 / 729 * b ^ 3 + 368 / 81 * a * b ^ 2 + 4256 / 243 * a ^ 2 * b +
          11512 / 729 * a ^ 3 := by positivity
    linarith
  · have h_id :
        52 - (-256 / 27 * c + 16 / 3 * c ^ 2 + 8 / 3 * c ^ 3) =
          11552 / 729 * b ^ 3 + 3520 / 81 * a * b ^ 2 + 7408 / 243 * a ^ 2 * b +
            152 / 729 * a ^ 3 := by ring
    have h_p :
        0 ≤ 11552 / 729 * b ^ 3 + 3520 / 81 * a * b ^ 2 + 7408 / 243 * a ^ 2 * b +
          152 / 729 * a ^ 3 := by positivity
    linarith
  · have h_id :
        32 / 3 * c ^ 2 - 20 / 3 * c ^ 3 + c ^ 4 =
          80 / 81 * b ^ 4 + 448 / 81 * a * b ^ 3 + 248 / 27 * a ^ 2 * b ^ 2 +
            320 / 81 * a ^ 3 * b + 25 / 81 * a ^ 4 := by ring
    rw [h_id]; positivity
  · have h_id :
        8 - (32 / 3 * c ^ 2 - 20 / 3 * c ^ 3 + c ^ 4) =
          16 / 27 * b ^ 4 + 64 / 81 * a * b ^ 3 + 8 / 27 * a ^ 2 * b ^ 2 +
            64 / 27 * a ^ 3 * b + 103 / 81 * a ^ 4 := by ring
    have h_p :
        0 ≤ 16 / 27 * b ^ 4 + 64 / 81 * a * b ^ 3 + 8 / 27 * a ^ 2 * b ^ 2 +
          64 / 27 * a ^ 3 * b + 103 / 81 * a ^ 4 := by positivity
    linarith
  · have hc0 : 0 ≤ c := by linarith [hc.1]
    have h_id :
        (-16 / 3 * c ^ 3 + 2 * c ^ 4) - (-11) =
          1 / 3 + 2 * (c - 2) ^ 2 * (c ^ 2 + 4 / 3 * c + 4 / 3) := by ring
    have h_p : 0 ≤ 2 * (c - 2) ^ 2 * (c ^ 2 + 4 / 3 * c + 4 / 3) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by positivity)
    linarith
  · have hc0 : 0 ≤ c := by linarith [hc.1]
    have h_id : -(-16 / 3 * c ^ 3 + 2 * c ^ 4) = 2 * c ^ 3 * (8 / 3 - c) := by ring
    have h_p : 0 ≤ 2 * c ^ 3 * (8 / 3 - c) := mul_nonneg (by positivity) (by linarith [hc.2])
    linarith
  · have h_pow : c ^ 4 ≤ (5 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith [hc.1]) hc.2 4
    linarith

private lemma stableQ_bounds {r c : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 10))
    (hc : c ∈ Set.Icc (1 : ℝ) (5 / 2)) :
    -(42 : ℝ) / 5 ≤ stableQ r c ∧ stableQ r c ≤ 0 := by
  rcases hr with ⟨hr0, hr10⟩
  rcases stableQ_coeff_bounds hc with
    ⟨⟨hq0_lo, hq0_up⟩, ⟨hq1_lo, hq1_up⟩, ⟨hq2_lo, hq2_up⟩, ⟨hq3_lo, hq3_up⟩,
      ⟨hq4_lo, hq4_up⟩, ⟨hq5_lo, hq5_up⟩, ⟨hq6_lo, hq6_up⟩⟩
  have hr2 : r ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ hr0 hr10 2
  have hr3 : r ^ 3 ≤ (1 / 10) ^ 3 := pow_le_pow_left₀ hr0 hr10 3
  have hr4 : r ^ 4 ≤ (1 / 10) ^ 4 := pow_le_pow_left₀ hr0 hr10 4
  have hr5 : r ^ 5 ≤ (1 / 10) ^ 5 := pow_le_pow_left₀ hr0 hr10 5
  have hr6 : r ^ 6 ≤ (1 / 10) ^ 6 := pow_le_pow_left₀ hr0 hr10 6
  unfold stableQ
  constructor
  · have t1 : 0 ≤ r * (-256 / 81 + 536 / 27 * c - 6 * c ^ 2) := mul_nonneg hr0 hq1_lo
    have t2 : -31 * r ^ 2 ≤ r ^ 2 * (256 / 81 + 64 / 27 * c - 49 / 3 * c ^ 2 + 4 * c ^ 3) := by
      have h := mul_le_mul_of_nonneg_left hq2_lo (sq_nonneg r); linarith
    have t3 : -2 * r ^ 3 ≤ r ^ 3 * (-256 / 27 * c + 16 / 3 * c ^ 2 + 8 / 3 * c ^ 3) := by
      have h := mul_le_mul_of_nonneg_left hq3_lo (by positivity : 0 ≤ r ^ 3); linarith
    have t4 : 0 ≤ r ^ 4 * (32 / 3 * c ^ 2 - 20 / 3 * c ^ 3 + c ^ 4) :=
      mul_nonneg (by positivity) hq4_lo
    have t5 : -11 * r ^ 5 ≤ r ^ 5 * (-16 / 3 * c ^ 3 + 2 * c ^ 4) := by
      have h := mul_le_mul_of_nonneg_left hq5_lo (by positivity : 0 ≤ r ^ 5); linarith
    have t6 : 0 ≤ r ^ 6 * c ^ 4 := mul_nonneg (by positivity) hq6_lo
    linarith
  · have t1 : r * (-256 / 81 + 536 / 27 * c - 6 * c ^ 2) ≤ 14 * r := by
      have h := mul_le_mul_of_nonneg_left hq1_up hr0; linarith
    have t2 : r ^ 2 * (256 / 81 + 64 / 27 * c - 49 / 3 * c ^ 2 + 4 * c ^ 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hq2_up
    have t3 : r ^ 3 * (-256 / 27 * c + 16 / 3 * c ^ 2 + 8 / 3 * c ^ 3) ≤ 52 * r ^ 3 := by
      have h := mul_le_mul_of_nonneg_left hq3_up (by positivity : 0 ≤ r ^ 3); linarith
    have t4 : r ^ 4 * (32 / 3 * c ^ 2 - 20 / 3 * c ^ 3 + c ^ 4) ≤ 8 * r ^ 4 := by
      have h := mul_le_mul_of_nonneg_left hq4_up (by positivity : 0 ≤ r ^ 4); linarith
    have t5 : r ^ 5 * (-16 / 3 * c ^ 3 + 2 * c ^ 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hq5_up
    have t6 : r ^ 6 * c ^ 4 ≤ 40 * r ^ 6 := by
      have h := mul_le_mul_of_nonneg_left hq6_up (by positivity : 0 ≤ r ^ 6); linarith
    linarith

/-- Second-order lower bound on `X(r, s) + Y(r, s)` along `s = 1 - 4 / 3 r + c r²` for
`r ∈ [0, 1 / 10]` and `c ∈ [1, 5 / 2]`. -/
theorem backwardX_add_backwardY_ge_of_stable {r c : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 10))
    (hc : c ∈ Set.Icc (1 : ℝ) (5 / 2)) :
    1 - 4 / 3 * r + (11 / 9 - 1 / 2 * c) * r ^ 2 - 5 * r ^ 3 ≤
      backwardX r (1 - 4 / 3 * r + c * r ^ 2) + backwardY r (1 - 4 / 3 * r + c * r ^ 2) := by
  have hrad := stable_radicand_nonneg hr hc
  rcases hr with ⟨hr0, hr10⟩
  rcases hc with ⟨hc1, hc5⟩
  set s := 1 - 4 / 3 * r + c * r ^ 2
  have hX_ge : 1 - 8 / 3 * r + (2 * c - 8 / 9) * r ^ 2 ≤ backwardX r s := by
    rw [backwardX_def]
    have h_id :
        (1 + r) * (1 - 4 / 3 * r + c * r ^ 2) ^ 2 - r -
            (1 - 8 / 3 * r + (2 * c - 8 / 9) * r ^ 2) =
          r ^ 3 * (5 / 72 + (5 / 2 - c) * (41 / 60 - c / 10) +
            c * (8 / 3 - c) * (1 / 10 - r) + c ^ 2 * r ^ 2) := by ring
    have h_inner :
        0 ≤ 5 / 72 + (5 / 2 - c) * (41 / 60 - c / 10) +
          c * (8 / 3 - c) * (1 / 10 - r) + c ^ 2 * r ^ 2 := by
      have h1 : 0 ≤ (5 / 2 - c) * (41 / 60 - c / 10) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ c * (8 / 3 - c) * (1 / 10 - r) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have h3 : 0 ≤ c ^ 2 * r ^ 2 := by positivity
      linarith
    have h_prod : 0 ≤ r ^ 3 * (5 / 72 + (5 / 2 - c) * (41 / 60 - c / 10) +
        c * (8 / 3 - c) * (1 / 10 - r) + c ^ 2 * r ^ 2) :=
      mul_nonneg (by positivity) h_inner
    dsimp only [s]
    linarith
  have hY_ge : 4 / 3 * r + (19 / 9 - 5 / 2 * c) * r ^ 2 - 5 * r ^ 3 ≤ backwardY r s := by
    let P := 4 / 3 * r + (19 / 9 - 5 / 2 * c) * r ^ 2
    have h_lin : 9 / 10 ≤ 4 / 3 + (19 / 9 - 5 / 2 * c) * r := by
      have h_id_lin :
          4 / 3 + (19 / 9 - 5 / 2 * c) * r - 9 / 10 =
            7 / 360 + 149 / 36 * (1 / 10 - r) + 5 / 2 * (5 / 2 - c) * r := by ring
      have h_c_r : 0 ≤ 5 / 2 * (5 / 2 - c) * r :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hr0
      linarith
    have hr2 : r ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ hr0 hr10 2
    have hP_sub_nonneg : 0 ≤ P - 5 * r ^ 3 := by
      have h_eq : P - 5 * r ^ 3 = r * ((4 / 3 + (19 / 9 - 5 / 2 * c) * r) - 5 * r ^ 2) := by
        dsimp [P]; ring
      rw [h_eq]
      exact mul_nonneg hr0 (by linarith)
    rw [backwardY_def, Real.le_sqrt hP_sub_nonneg hrad, stable_radicand_eq_sq_add_r4_mul_stableQ]
    have hQ_lo := (stableQ_bounds ⟨hr0, hr10⟩ ⟨hc1, hc5⟩).1
    have h_diff :
        P ^ 2 + r ^ 4 * stableQ r c - (P - 5 * r ^ 3) ^ 2 =
          r ^ 4 * (stableQ r c + 10 * (4 / 3 + (19 / 9 - 5 / 2 * c) * r) - 25 * r ^ 2) := by
      dsimp [P]; ring
    have h_prod :
        0 ≤ r ^ 4 * (stableQ r c + 10 * (4 / 3 + (19 / 9 - 5 / 2 * c) * r) - 25 * r ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    dsimp only [P] at h_diff ⊢
    linarith
  linarith

/-- Second-order upper bound on `X(r, s) + Y(r, s)` along `s = 1 - 4 / 3 r + c r²` for
`r ∈ [0, 1 / 10]` and `c ∈ [1, 5 / 2]`. -/
theorem backwardX_add_backwardY_le_of_stable {r c : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 10))
    (hc : c ∈ Set.Icc (1 : ℝ) (5 / 2)) :
    backwardX r (1 - 4 / 3 * r + c * r ^ 2) + backwardY r (1 - 4 / 3 * r + c * r ^ 2) ≤
      1 - 4 / 3 * r + (11 / 9 - 1 / 2 * c) * r ^ 2 + 2 * r ^ 3 := by
  rcases hr with ⟨hr0, hr10⟩
  rcases hc with ⟨hc1, hc5⟩
  set s := 1 - 4 / 3 * r + c * r ^ 2
  have h_cr : c * r ≤ (5 / 2) * (1 / 10) := mul_le_mul hc5 hr10 hr0 (by norm_num)
  have hX_le : backwardX r s ≤ 1 - 8 / 3 * r + (2 * c - 8 / 9) * r ^ 2 + 2 * r ^ 3 := by
    rw [backwardX_def]
    have h_id :
        (1 - 8 / 3 * r + (2 * c - 8 / 9) * r ^ 2 + 2 * r ^ 3) -
            ((1 + r) * (1 - 4 / 3 * r + c * r ^ 2) ^ 2 - r) =
          r ^ 3 * ((2 / 9 + 2 / 3 * c - c ^ 2 * r ^ 2) + r * c * (8 / 3 - c)) := by ring
    have h_cr2 : c ^ 2 * r ^ 2 ≤ (1 / 4) ^ 2 := by
      have h_eq : c ^ 2 * r ^ 2 = (c * r) ^ 2 := by ring
      rw [h_eq]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h_rc : 0 ≤ r * c * (8 / 3 - c) :=
      mul_nonneg (mul_nonneg hr0 (by linarith)) (by linarith)
    have h_prod : 0 ≤ r ^ 3 * ((2 / 9 + 2 / 3 * c - c ^ 2 * r ^ 2) + r * c * (8 / 3 - c)) :=
      mul_nonneg (by positivity) (by linarith)
    dsimp only [s]
    linarith
  have hY_le : backwardY r s ≤ 4 / 3 * r + (19 / 9 - 5 / 2 * c) * r ^ 2 := by
    let P := 4 / 3 * r + (19 / 9 - 5 / 2 * c) * r ^ 2
    have hP_nonneg : 0 ≤ P := by
      have h_eq : P = r * (4 / 3 + 19 / 9 * r - 5 / 2 * (c * r)) := by dsimp [P]; ring
      rw [h_eq]
      exact mul_nonneg hr0 (by linarith)
    rw [backwardY_def, Real.sqrt_le_iff]
    refine ⟨hP_nonneg, ?_⟩
    rw [stable_radicand_eq_sq_add_r4_mul_stableQ]
    have hQ_up := (stableQ_bounds ⟨hr0, hr10⟩ ⟨hc1, hc5⟩).2
    have h_nonpos : r ^ 4 * stableQ r c ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hQ_up
    linarith
  linarith

/-! ### Invariance of the quadratic coefficient `c' ∈ [1, 5 / 2]` and step monotonicity -/

/-- Quadratic coefficient `c' = (s' + 4 / 3 r' - 1) / (r')²` expressing the reconstructed
contraction factor `(r', s') = G(r, s)` in the form `s' = 1 - 4 / 3 r' + c' (r')²`. -/
noncomputable def backwardQuadCoeff (r s : ℝ) : ℝ :=
  ((backwardMap (r, s)).2 + 4 / 3 * (backwardMap (r, s)).1 - 1) / (backwardMap (r, s)).1 ^ 2

/-- Definitional unfolding of `backwardQuadCoeff`. -/
theorem backwardQuadCoeff_def (r s : ℝ) :
    backwardQuadCoeff r s =
      ((backwardMap (r, s)).2 + 4 / 3 * (backwardMap (r, s)).1 - 1) /
        (backwardMap (r, s)).1 ^ 2 := by
  unfold backwardQuadCoeff
  rfl

/-- On `backwardDomain`, the reconstructed pair `(r', s') = G(r, s)` satisfies the exact identity
`s' = 1 - 4 / 3 r' + backwardQuadCoeff r s * (r')²`. -/
theorem backwardMap_snd_eq_backwardQuadCoeff {r s : ℝ} (hp : (r, s) ∈ backwardDomain) :
    (backwardMap (r, s)).2 =
      1 - 4 / 3 * (backwardMap (r, s)).1 + backwardQuadCoeff r s * (backwardMap (r, s)).1 ^ 2 := by
  have hr'_pos : 0 < (backwardMap (r, s)).1 :=
    fst_pos_of_mem_forwardDomain (backwardMap_mem_forwardDomain hp)
  have hsq_ne : (backwardMap (r, s)).1 ^ 2 ≠ 0 := pow_ne_zero 2 hr'_pos.ne'
  rw [backwardQuadCoeff_def, div_mul_cancel₀ _ hsq_ne]
  ring

private lemma backwardQuadCoeff_eq_cubic {r s : ℝ} (hp : (r, s) ∈ backwardDomain) :
    backwardQuadCoeff r s =
      ((backwardX r s + backwardY r s) ^ 2 * (backwardX r s + backwardY r s - 1) +
        4 / 3 * r * (backwardX r s + backwardY r s)) / r ^ 2 := by
  have hr_pos : 0 < r := (mem_backwardDomain_iff.mp hp).1
  have hs'_low : (5 : ℝ) / 12 ≤ backwardX r s + backwardY r s :=
    five_twelfths_le_backwardX_add_backwardY hp
  have hs'_pos : 0 < backwardX r s + backwardY r s := by linarith
  rw [backwardQuadCoeff_def, backwardMap_fst, backwardMap_snd]
  field_simp [hr_pos.ne', hs'_pos.ne']
  ring

private lemma cubic_lower_poly_ge {r c : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 10))
    (hc : c ∈ Set.Icc (1 : ℝ) (5 / 2)) :
    let L := 1 - 4 / 3 * r + (11 / 9 - 1 / 2 * c) * r ^ 2 - 5 * r ^ 3
    let U := 1 - 4 / 3 * r + (11 / 9 - 1 / 2 * c) * r ^ 2 + 2 * r ^ 3
    1 * r ^ 2 ≤ U ^ 2 * (L - 1) + 4 / 3 * r * L := by
  intro L U
  rcases hr with ⟨hr0, hr10⟩
  have ha : 0 ≤ c - 1 := sub_nonneg.mpr hc.1
  have hb : 0 ≤ 5 / 2 - c := sub_nonneg.mpr hc.2
  have hr2 : r ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ hr0 hr10 2
  have h_exp :
      U ^ 2 * (L - 1) =
        -4 / 3 * r + (-1 / 2 * c + 43 / 9) * r ^ 2 + (8 / 3 * c - 125 / 9) * r ^ 3 +
          (1 / 2 * c ^ 2 - 46 / 9 * c + 1418 / 81) * r ^ 4 +
          (-c ^ 2 + 71 / 9 * c - 1222 / 81) * r ^ 5 +
          (-1 / 8 * c ^ 3 + 11 / 12 * c ^ 2 - 193 / 54 * c - 10873 / 729) * r ^ 6 +
          (-1 / 4 * c ^ 2 + 11 / 9 * c + 1607 / 81) * r ^ 7 +
          (8 * c - 176 / 9) * r ^ 8 - 20 * r ^ 9 := by
    dsimp [U, L]; ring
  have hb4 : 7 ≤ 1 / 2 * c ^ 2 - 46 / 9 * c + 1418 / 81 := by
    let a := c - 1; let b := 5 / 2 - c
    have h_id :
        (1 / 2 * c ^ 2 - 46 / 9 * c + 1418 / 81) - 7 =
          1910 / 729 * b ^ 2 + 1822 / 729 * a * b + 553 / 1458 * a ^ 2 := by ring
    have h_p : 0 ≤ 1910 / 729 * b ^ 2 + 1822 / 729 * a * b + 553 / 1458 * a ^ 2 := by positivity
    linarith
  have hb5 : -9 ≤ -c ^ 2 + 71 / 9 * c - 1222 / 81 := by
    let a := c - 1; let b := 5 / 2 - c
    have h_id :
        (-c ^ 2 + 71 / 9 * c - 1222 / 81) - (-9) =
          260 / 729 * b ^ 2 + 3382 / 729 * a * b + 2393 / 729 * a ^ 2 := by ring
    have h_p : 0 ≤ 260 / 729 * b ^ 2 + 3382 / 729 * a * b + 2393 / 729 * a ^ 2 := by positivity
    linarith
  have hb6 : -21 ≤ -1 / 8 * c ^ 3 + 11 / 12 * c ^ 2 - 193 / 54 * c - 10873 / 729 := by
    let a := c - 1; let b := 5 / 2 - c
    have h_id :
        (-1 / 8 * c ^ 3 + 11 / 12 * c ^ 2 - 193 / 54 * c - 10873 / 729) - (-21) =
          19261 / 19683 * b ^ 3 + 26183 / 13122 * a * b ^ 2 +
            37165 / 26244 * a ^ 2 * b + 43199 / 157464 * a ^ 3 := by ring
    have h_p :
        0 ≤ 19261 / 19683 * b ^ 3 + 26183 / 13122 * a * b ^ 2 +
          37165 / 26244 * a ^ 2 * b + 43199 / 157464 * a ^ 3 := by positivity
    linarith
  have hb7 : 20 ≤ -1 / 4 * c ^ 2 + 11 / 9 * c + 1607 / 81 := by
    let a := c - 1; let b := 5 / 2 - c
    have h_id :
        (-1 / 4 * c ^ 2 + 11 / 9 * c + 1607 / 81) - 20 =
          263 / 729 * b ^ 2 + 877 / 729 * a * b + 1727 / 2916 * a ^ 2 := by ring
    have h_p : 0 ≤ 263 / 729 * b ^ 2 + 877 / 729 * a * b + 1727 / 2916 * a ^ 2 := by positivity
    linarith
  have hb8 : -12 ≤ 8 * c - 176 / 9 := by linarith [hc.1]
  have hr4_pos : 0 ≤ r ^ 4 := by positivity
  have t4 := mul_le_mul_of_nonneg_right hb4 hr4_pos
  have t5 := mul_le_mul_of_nonneg_right hb5 (by positivity : 0 ≤ r ^ 5)
  have t6 := mul_le_mul_of_nonneg_right hb6 (by positivity : 0 ≤ r ^ 6)
  have t7 := mul_le_mul_of_nonneg_right hb7 (by positivity : 0 ≤ r ^ 7)
  have t8 := mul_le_mul_of_nonneg_right hb8 (by positivity : 0 ≤ r ^ 8)
  have h_rem :
      2 * r ^ 4 - 9 * r ^ 5 - 21 * r ^ 6 + 20 * r ^ 7 - 12 * r ^ 8 - 20 * r ^ 9 =
        r ^ 4 * ((2 - 9 * r - 21 * r ^ 2) + r ^ 3 * (20 - 12 * r - 20 * r ^ 2)) := by ring
  have h_rem_prod :
      0 ≤ r ^ 4 * ((2 - 9 * r - 21 * r ^ 2) + r ^ 3 * (20 - 12 * r - 20 * r ^ 2)) :=
    mul_nonneg hr4_pos (add_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith)))
  have h_tail :
      5 * r ^ 4 ≤
        (1 / 2 * c ^ 2 - 46 / 9 * c + 1418 / 81) * r ^ 4 +
          (-c ^ 2 + 71 / 9 * c - 1222 / 81) * r ^ 5 +
          (-1 / 8 * c ^ 3 + 11 / 12 * c ^ 2 - 193 / 54 * c - 10873 / 729) * r ^ 6 +
          (-1 / 4 * c ^ 2 + 11 / 9 * c + 1607 / 81) * r ^ 7 +
          (8 * c - 176 / 9) * r ^ 8 - 20 * r ^ 9 := by linarith
  have h_comb :
      (-4 / 3 * r + (-1 / 2 * c + 43 / 9) * r ^ 2 + (8 / 3 * c - 125 / 9) * r ^ 3 + 5 * r ^ 4) +
          4 / 3 * r * L - 1 * r ^ 2 =
        r ^ 2 * (2 - c / 2 + (2 * c - 331 / 27) * r - 5 / 3 * r ^ 2) := by
    dsimp [L]; ring
  have h_quad : 0 ≤ 2 - c / 2 + (2 * c - 331 / 27) * r - 5 / 3 * r ^ 2 := by
    have h_id2 :
        2 - c / 2 + (2 * c - 331 / 27) * r - 5 / 3 * r ^ 2 =
          1 / 135 + (5 / 2 - c) * (1 / 2 - 2 * r) + 196 / 27 * (1 / 10 - r) +
            5 / 3 * (1 / 100 - r ^ 2) := by ring
    have h_c_term : 0 ≤ (5 / 2 - c) * (1 / 2 - 2 * r) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h_r2_quad : 0 ≤ r ^ 2 * (2 - c / 2 + (2 * c - 331 / 27) * r - 5 / 3 * r ^ 2) :=
    mul_nonneg (sq_nonneg r) h_quad
  linarith

private lemma cubic_upper_poly_le {r c : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 10))
    (hc : c ∈ Set.Icc (1 : ℝ) (5 / 2)) :
    let L := 1 - 4 / 3 * r + (11 / 9 - 1 / 2 * c) * r ^ 2 - 5 * r ^ 3
    let U := 1 - 4 / 3 * r + (11 / 9 - 1 / 2 * c) * r ^ 2 + 2 * r ^ 3
    L ^ 2 * (U - 1) + 4 / 3 * r * U ≤ (5 / 2) * r ^ 2 := by
  intro L U
  rcases hr with ⟨hr0, hr10⟩
  let a := c - 1
  let b := 5 / 2 - c
  have ha : 0 ≤ a := sub_nonneg.mpr hc.1
  have hb : 0 ≤ b := sub_nonneg.mpr hc.2
  have h_exp :
      L ^ 2 * (U - 1) =
        -4 / 3 * r + (-1 / 2 * c + 43 / 9) * r ^ 2 + (8 / 3 * c - 62 / 9) * r ^ 3 +
          (1 / 2 * c ^ 2 - 46 / 9 * c + 1418 / 81) * r ^ 4 +
          (-c ^ 2 + 71 / 9 * c - 2230 / 81) * r ^ 5 +
          (-1 / 8 * c ^ 3 + 11 / 12 * c ^ 2 - 697 / 54 * c + 5759 / 729) * r ^ 6 +
          (-2 * c ^ 2 + 88 / 9 * c - 1508 / 81) * r ^ 7 +
          (-5 / 2 * c + 55 / 9) * r ^ 8 + 50 * r ^ 9 := by
    dsimp [U, L]; ring
  have ha4 : 1 / 2 * c ^ 2 - 46 / 9 * c + 1418 / 81 ≤ 13 := by
    have h_id :
        13 - (1 / 2 * c ^ 2 - 46 / 9 * c + 1418 / 81) =
          34 / 729 * b ^ 2 + 2066 / 729 * a * b + 3335 / 1458 * a ^ 2 := by ring
    have h_p : 0 ≤ 34 / 729 * b ^ 2 + 2066 / 729 * a * b + 3335 / 1458 * a ^ 2 := by positivity
    linarith
  have ha5 : -c ^ 2 + 71 / 9 * c - 2230 / 81 ≤ 0 := by
    have h_id :
        -(-c ^ 2 + 71 / 9 * c - 2230 / 81) =
          6688 / 729 * b ^ 2 + 10514 / 729 * a * b + 4555 / 729 * a ^ 2 := by ring
    have h_p : 0 ≤ 6688 / 729 * b ^ 2 + 10514 / 729 * a * b + 4555 / 729 * a ^ 2 := by positivity
    linarith
  have ha6 : -1 / 8 * c ^ 3 + 11 / 12 * c ^ 2 - 697 / 54 * c + 5759 / 729 ≤ 0 := by
    have h_id :
        -(-1 / 8 * c ^ 3 + 11 / 12 * c ^ 2 - 697 / 54 * c + 5759 / 729) =
          24587 / 19683 * b ^ 3 + 115945 / 13122 * a * b ^ 2 +
            355955 / 26244 * a ^ 2 * b + 960769 / 157464 * a ^ 3 := by ring
    have h_p :
        0 ≤ 24587 / 19683 * b ^ 3 + 115945 / 13122 * a * b ^ 2 +
          355955 / 26244 * a ^ 2 * b + 960769 / 157464 * a ^ 3 := by positivity
    linarith
  have ha7 : -2 * c ^ 2 + 88 / 9 * c - 1508 / 81 ≤ 0 := by
    have h_id :
        -(-2 * c ^ 2 + 88 / 9 * c - 1508 / 81) =
          3512 / 729 * b ^ 2 + 4216 / 729 * a * b + 2162 / 729 * a ^ 2 := by ring
    have h_p : 0 ≤ 3512 / 729 * b ^ 2 + 4216 / 729 * a * b + 2162 / 729 * a ^ 2 := by positivity
    linarith
  have ha8 : -5 / 2 * c + 55 / 9 ≤ 4 := by linarith [hc.1]
  have hr4_pos : 0 ≤ r ^ 4 := by positivity
  have t4 := mul_le_mul_of_nonneg_right ha4 hr4_pos
  have t5 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ r ^ 5) ha5
  have t6 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ r ^ 6) ha6
  have t7 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ r ^ 7) ha7
  have t8 := mul_le_mul_of_nonneg_right ha8 (by positivity : 0 ≤ r ^ 8)
  have h_rem :
      14 * r ^ 4 - (13 * r ^ 4 + 4 * r ^ 8 + 50 * r ^ 9) =
        r ^ 4 * (1 - 4 * r ^ 4 - 50 * r ^ 5) := by ring
  have hr4_bound : r ^ 4 ≤ (1 / 10) ^ 4 := pow_le_pow_left₀ hr0 hr10 4
  have hr5_bound : r ^ 5 ≤ (1 / 10) ^ 5 := pow_le_pow_left₀ hr0 hr10 5
  have h_rem_prod : 0 ≤ r ^ 4 * (1 - 4 * r ^ 4 - 50 * r ^ 5) :=
    mul_nonneg hr4_pos (by linarith)
  have h_tail :
      (1 / 2 * c ^ 2 - 46 / 9 * c + 1418 / 81) * r ^ 4 +
          (-c ^ 2 + 71 / 9 * c - 2230 / 81) * r ^ 5 +
          (-1 / 8 * c ^ 3 + 11 / 12 * c ^ 2 - 697 / 54 * c + 5759 / 729) * r ^ 6 +
          (-2 * c ^ 2 + 88 / 9 * c - 1508 / 81) * r ^ 7 +
          (-5 / 2 * c + 55 / 9) * r ^ 8 + 50 * r ^ 9 ≤
        14 * r ^ 4 := by linarith
  have h_comb :
      (5 / 2) * r ^ 2 -
          ((-4 / 3 * r + (-1 / 2 * c + 43 / 9) * r ^ 2 +
            (8 / 3 * c - 62 / 9) * r ^ 3 + 14 * r ^ 4) + 4 / 3 * r * U) =
        r ^ 2 * ((c - 1) * (1 / 2 - 2 * r) + r * (88 / 27 - 50 / 3 * r)) := by
    dsimp [U]; ring
  have h_quad : 0 ≤ r ^ 2 * ((c - 1) * (1 / 2 - 2 * r) + r * (88 / 27 - 50 / 3 * r)) :=
    mul_nonneg (sq_nonneg r)
      (add_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg hr0 (by linarith)))
  linarith

/-- For every `r ∈ (0, 1 / 10]` and `c ∈ [1, 5 / 2]` with `s = 1 - 4 / 3 r + c r²`, the backward
quadratic coefficient `backwardQuadCoeff r s` remains inside `[1, 5 / 2]`. -/
theorem backwardQuadCoeff_mem_Icc {r c : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) (1 / 10))
    (hc : c ∈ Set.Icc (1 : ℝ) (5 / 2)) :
    backwardQuadCoeff r (1 - 4 / 3 * r + c * r ^ 2) ∈ Set.Icc (1 : ℝ) (5 / 2) := by
  have hp : (r, 1 - 4 / 3 * r + c * r ^ 2) ∈ backwardDomain := stable_mem_backwardDomain hr hc
  rcases hr with ⟨hr0, hr10⟩
  rcases hc with ⟨hc1, hc5⟩
  set s := 1 - 4 / 3 * r + c * r ^ 2
  set S := backwardX r s + backwardY r s
  set L := 1 - 4 / 3 * r + (11 / 9 - 1 / 2 * c) * r ^ 2 - 5 * r ^ 3
  set U := 1 - 4 / 3 * r + (11 / 9 - 1 / 2 * c) * r ^ 2 + 2 * r ^ 3
  have hL_le_S : L ≤ S := backwardX_add_backwardY_ge_of_stable ⟨hr0.le, hr10⟩ ⟨hc1, hc5⟩
  have hS_le_U : S ≤ U := backwardX_add_backwardY_le_of_stable ⟨hr0.le, hr10⟩ ⟨hc1, hc5⟩
  have hr2 : r ^ 2 ≤ 1 / 100 := by
    have h := pow_le_pow_left₀ hr0.le hr10 2
    linarith
  have hr3 : r ^ 3 ≤ 1 / 1000 := by
    have h := pow_le_pow_left₀ hr0.le hr10 3
    linarith
  have hL_pos : 0 ≤ L := by
    have hcr2 : c * r ^ 2 ≤ 1 / 40 := by
      have h := mul_le_mul hc5 hr2 (sq_nonneg r) (by norm_num)
      linarith
    have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
    have h_L_eq : L = 1 - 4 / 3 * r + 11 / 9 * r ^ 2 - 1 / 2 * (c * r ^ 2) - 5 * r ^ 3 := by
      dsimp [L]; ring
    rw [h_L_eq]
    linarith
  have hU_le_one : U ≤ 1 := by
    have h_diff : 1 - U = r * (4 / 3 - 11 / 9 * r + 1 / 2 * (c * r) - 2 * r ^ 2) := by
      dsimp [U]; ring
    have hcr : 0 ≤ c * r := by positivity
    have h_prod : 0 ≤ r * (4 / 3 - 11 / 9 * r + 1 / 2 * (c * r) - 2 * r ^ 2) :=
      mul_nonneg hr0.le (by linarith)
    linarith
  have hS_nonneg : 0 ≤ S := hL_pos.trans hL_le_S
  have hL_sq_le_S_sq : L ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hL_pos hL_le_S 2
  have hS_sq_le_U_sq : S ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hS_nonneg hS_le_U 2
  have h_cubic_up : S ^ 2 * (S - 1) ≤ L ^ 2 * (U - 1) := by
    have hmul : L ^ 2 * (1 - U) ≤ S ^ 2 * (1 - S) :=
      mul_le_mul hL_sq_le_S_sq (by linarith) (by linarith) (sq_nonneg S)
    linarith
  have h_cubic_lo : U ^ 2 * (L - 1) ≤ S ^ 2 * (S - 1) := by
    have hmul : S ^ 2 * (1 - S) ≤ U ^ 2 * (1 - L) :=
      mul_le_mul hS_sq_le_U_sq (by linarith) (by linarith) (sq_nonneg U)
    linarith
  rw [Set.mem_Icc, backwardQuadCoeff_eq_cubic hp]
  have hr_sq_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  constructor
  · rw [le_div_iff₀ hr_sq_pos]
    have h_lin : 4 / 3 * r * L ≤ 4 / 3 * r * S :=
      mul_le_mul_of_nonneg_left hL_le_S (by positivity)
    have h_poly : 1 * r ^ 2 ≤ U ^ 2 * (L - 1) + 4 / 3 * r * L :=
      cubic_lower_poly_ge ⟨hr0.le, hr10⟩ ⟨hc1, hc5⟩
    dsimp only [S] at h_cubic_lo h_lin ⊢
    linarith
  · rw [div_le_iff₀ hr_sq_pos]
    have h_lin : 4 / 3 * r * S ≤ 4 / 3 * r * U :=
      mul_le_mul_of_nonneg_left hS_le_U (by positivity)
    have h_poly : L ^ 2 * (U - 1) + 4 / 3 * r * U ≤ (5 / 2) * r ^ 2 :=
      cubic_upper_poly_le ⟨hr0.le, hr10⟩ ⟨hc1, hc5⟩
    dsimp only [S] at h_cubic_up h_lin ⊢
    linarith

/-- Existential formulation of quadratic-coefficient invariance under `backwardMap`: for
`r ∈ (0, 1 / 10]` and `c ∈ [1, 5 / 2]` with `s = 1 - 4 / 3 r + c r²`, `(r, s) ∈ backwardDomain`,
`G(r, s) ∈ forwardDomain`, and `(G(r, s))₂ = 1 - 4 / 3 (G(r, s))₁ + c' (G(r, s))₁²` for some
`c' ∈ [1, 5 / 2]`. -/
theorem exists_quadCoeff_backwardMap_of_stable {r c : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) (1 / 10))
    (hc : c ∈ Set.Icc (1 : ℝ) (5 / 2)) :
    (r, 1 - 4 / 3 * r + c * r ^ 2) ∈ backwardDomain ∧
      backwardMap (r, 1 - 4 / 3 * r + c * r ^ 2) ∈ forwardDomain ∧
      ∃ c' ∈ Set.Icc (1 : ℝ) (5 / 2),
        (backwardMap (r, 1 - 4 / 3 * r + c * r ^ 2)).2 =
          1 - 4 / 3 * (backwardMap (r, 1 - 4 / 3 * r + c * r ^ 2)).1 +
            c' * (backwardMap (r, 1 - 4 / 3 * r + c * r ^ 2)).1 ^ 2 := by
  have hp : (r, 1 - 4 / 3 * r + c * r ^ 2) ∈ backwardDomain := stable_mem_backwardDomain hr hc
  exact ⟨hp, backwardMap_mem_forwardDomain hp,
    backwardQuadCoeff r (1 - 4 / 3 * r + c * r ^ 2), backwardQuadCoeff_mem_Icc hr hc,
    backwardMap_snd_eq_backwardQuadCoeff hp⟩

/-- Polynomial monotonicity inequality `(1 - s)(2 s + 1) < (1 + s) r (2 s + r)` along the stable
family `s = 1 - 4 / 3 r + c r²` for `r ∈ (0, 1 / 10]` and `c ∈ [1, 5 / 2]`. -/
theorem stable_monotone_poly_lt {r c : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) (1 / 10))
    (hc : c ∈ Set.Icc (1 : ℝ) (5 / 2)) :
    (1 - (1 - 4 / 3 * r + c * r ^ 2)) * (2 * (1 - 4 / 3 * r + c * r ^ 2) + 1) <
      (1 + (1 - 4 / 3 * r + c * r ^ 2)) * r * (2 * (1 - 4 / 3 * r + c * r ^ 2) + r) := by
  rcases hr with ⟨hr0, hr10⟩
  rcases hc with ⟨hc1, hc5⟩
  set s := 1 - 4 / 3 * r + c * r ^ 2
  have h_id :
      (1 + s) * r * (2 * s + r) - (1 - s) * (2 * s + 1) =
        r ^ 2 * ((3 * c - 22 / 9 + (2 * c ^ 2 - 13 / 3 * c) * r ^ 2) +
          (20 / 9 + 2 / 3 * c) * r + 2 * c ^ 2 * r ^ 3) := by
    dsimp [s]; ring
  have hr2_le : r ^ 2 ≤ (1 / 10) ^ 2 := pow_le_pow_left₀ hr0.le hr10 2
  have h_quad : 0 < 3 * c - 22 / 9 + (2 * c ^ 2 - 13 / 3 * c) * r ^ 2 := by
    by_cases hsign : 0 ≤ 2 * c ^ 2 - 13 / 3 * c
    · have h_nonneg : 0 ≤ (2 * c ^ 2 - 13 / 3 * c) * r ^ 2 := mul_nonneg hsign (sq_nonneg r)
      linarith
    · push Not at hsign
      have h_ge :
          (2 * c ^ 2 - 13 / 3 * c) * (1 / 100) ≤ (2 * c ^ 2 - 13 / 3 * c) * r ^ 2 := by
        have h_pos_neg : 0 ≤ -(2 * c ^ 2 - 13 / 3 * c) := by linarith
        have h_mul := mul_le_mul_of_nonneg_left hr2_le h_pos_neg
        linarith
      have h_min : 0 < 3 * c - 22 / 9 + (2 * c ^ 2 - 13 / 3 * c) * (1 / 100) := by
        have h_c2 : 0 ≤ c ^ 2 := sq_nonneg c
        linarith
      linarith
  have h_inner_pos :
      0 < (3 * c - 22 / 9 + (2 * c ^ 2 - 13 / 3 * c) * r ^ 2) +
        (20 / 9 + 2 / 3 * c) * r + 2 * c ^ 2 * r ^ 3 := by
    have h1 : 0 ≤ (20 / 9 + 2 / 3 * c) * r := mul_nonneg (by linarith) hr0.le
    have h2 : 0 ≤ 2 * c ^ 2 * r ^ 3 := by positivity
    linarith
  have h_pos : 0 < (1 + s) * r * (2 * s + r) - (1 - s) * (2 * s + 1) := by
    rw [h_id]
    exact mul_pos (sq_pos_of_pos hr0) h_inner_pos
  linarith

/-- Along the stable quadratic family `s = 1 - 4 / 3 r + c r²` (`r ∈ (0, 1 / 10]`,
`c ∈ [1, 5 / 2]`), the backward contraction update strictly decreases `s`: `(G(r, s))₂ < s`. -/
theorem backwardMap_snd_lt_of_stable {r c : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) (1 / 10))
    (hc : c ∈ Set.Icc (1 : ℝ) (5 / 2)) :
    (backwardMap (r, 1 - 4 / 3 * r + c * r ^ 2)).2 < 1 - 4 / 3 * r + c * r ^ 2 := by
  have hp : (r, 1 - 4 / 3 * r + c * r ^ 2) ∈ backwardDomain := stable_mem_backwardDomain hr hc
  rw [backwardMap_snd_lt_iff hp]
  exact stable_monotone_poly_lt hr hc

end StableRegionBounds

end Papers.arxiv_2602_04378
