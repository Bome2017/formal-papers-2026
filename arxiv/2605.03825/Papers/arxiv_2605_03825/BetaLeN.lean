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

public import Papers.arxiv_2605_03825.BetaLeNClaims

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conclusion of the `β ≤ n` Case of `arXiv:2605.03825`

This module completes Section 4 (`β ≤ n`) of Zhao, Wang, and Lu, *A generalization of
Erdős-Hajnal problem on paths with equal-degree endpoints* (`arXiv:2605.03825`), deriving a
contradiction with `2n^2 + 2n ≤ ∑ v, G.degree v` in both cases `|A| < n` (`beta_le_n_case1`)
and `n ≤ |A|` (`beta_le_n_case2`), and assembling the Section 4 contradiction `beta_le_n_false`.

## Main declarations

* `Papers.arxiv_2605_03825.sum_degree_insert_u_betaC_le`: degree-sum bound over `C ∪ {u}`.
* `Papers.arxiv_2605_03825.sum_degree_betaB_le`: degree-sum bound over `B`.
* `Papers.arxiv_2605_03825.beta_le_n_case1`: contradiction in Case 1 (`a < n`).
* `Papers.arxiv_2605_03825.beta_le_n_case2`: contradiction in Case 2 (`a ≥ n`).
* `Papers.arxiv_2605_03825.beta_le_n_false`: full Section 4 contradiction under `β ≤ n`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.03825`), Section 4
(`sec: beta < n`, L806–964):
* Case 1 (`a < n`, L808–899): `beta_le_n_case1` (with exact `(a + 1) * b` contribution on `B`).
* Case 2 (`a ≥ n`, L901–964): `beta_le_n_case2` (with exact `y₀(y₀ - 1) ≤ 8ℓb` and
  `y₀(a + 1) + 4ℓb` bounds on `Y₀`).

## Formalization notes

`main.tex` L822/L866 (Case 1 omitted `+ b` and reversed
`3Δ - 6ℓ - 4n - 1 < 0` deduction) and L907–908 (Case 2 triangular sum and `√(4ℓb)` bound) are
repaired here; see `Papers/arxiv_2605_03825/README.md` (`## Formalization Notes`),
`Sec4Case1ErrataWitness.lean`, and `Sec4Case2ErrataWitness.lean`.
-/

public section

namespace Papers.arxiv_2605_03825

open Finset
open SimpleGraph (IsEqualDegreePathFree isEqualDegreePathFree_def)

section BetaLeNDegreeBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- From Claim 4.2, the degree sum over `C ∪ {u}` is bounded above by
`(c + 1)(2Δ - c) / 2`. -/
theorem sum_degree_insert_u_betaC_le {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u : V}
    (hℓ : 3 ≤ ℓ) (hV : Fintype.card V = 2 * n + 1) (hu : G.degree u = G.maxDegree)
    (hfree : IsEqualDegreePathFree G (2 * ℓ + 1)) :
    2 * ∑ v ∈ insert u (betaC G ℓ n u), (G.degree v : ℝ) ≤
      (#(betaC G ℓ n u) + 1 : ℝ) * (2 * (G.maxDegree : ℝ) - (#(betaC G ℓ n u) : ℝ)) := by
  have hinj := claim_pairwise_distinct_deg_kCore_insert hℓ hV hu hfree
  have hbound := two_mul_sum_le_of_injOn (insert u (betaC G ℓ n u)) (fun v ↦ G.degree v)
    hinj (fun v _ ↦ G.degree_le_maxDegree v)
  have hcard : #(insert u (betaC G ℓ n u)) = #(betaC G ℓ n u) + 1 :=
    Finset.card_insert_of_notMem (u_notMem_betaC G ℓ n u)
  rw [hcard, Nat.cast_add, Nat.cast_one] at hbound
  linarith

/-- Degree-sum bound over `B` (`main.tex` L819–822): `∑_{v ∈ B} d(v) ≤ 4ℓb + (a + 1)b`. -/
theorem sum_degree_betaB_le {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u : V} :
    ∑ v ∈ betaB G ℓ n u, G.degree v ≤
      4 * ℓ * #(betaB G ℓ n u) + (#(betaA G ℓ n u) + 1) * #(betaB G ℓ n u) := by
  have hbij := sum_degree_betaB_eq G ℓ n u
  have hstep1 : ∑ v ∈ betaB1 G ℓ n u, G.degree v.1 ≤
      ∑ v ∈ betaB1 G ℓ n u,
        ((G.induce (betaV1 G ℓ n u : Set V)).degree v + #(betaA G ℓ n u) + 1) :=
    Finset.sum_le_sum fun v _ ↦ degree_le_induce_degree_add v
  have hstep2 :
      ∑ v ∈ betaB1 G ℓ n u,
          ((G.induce (betaV1 G ℓ n u : Set V)).degree v + #(betaA G ℓ n u) + 1) =
        ∑ v ∈ betaB1 G ℓ n u, (G.induce (betaV1 G ℓ n u : Set V)).degree v +
          (#(betaA G ℓ n u) + 1) * #(betaB1 G ℓ n u) := by
    have h1 :
        ∑ v ∈ betaB1 G ℓ n u,
            ((G.induce (betaV1 G ℓ n u : Set V)).degree v + (#(betaA G ℓ n u) + 1)) =
          ∑ v ∈ betaB1 G ℓ n u, (G.induce (betaV1 G ℓ n u : Set V)).degree v +
            ∑ _ ∈ betaB1 G ℓ n u, (#(betaA G ℓ n u) + 1) := Finset.sum_add_distrib
    have h2 : ∑ _ ∈ betaB1 G ℓ n u, (#(betaA G ℓ n u) + 1) =
        (#(betaA G ℓ n u) + 1) * #(betaB1 G ℓ n u) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc ∑ v ∈ betaB1 G ℓ n u,
            ((G.induce (betaV1 G ℓ n u : Set V)).degree v + #(betaA G ℓ n u) + 1)
        = ∑ v ∈ betaB1 G ℓ n u,
            ((G.induce (betaV1 G ℓ n u : Set V)).degree v + (#(betaA G ℓ n u) + 1)) := by
            refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ = ∑ v ∈ betaB1 G ℓ n u, (G.induce (betaV1 G ℓ n u : Set V)).degree v +
            (#(betaA G ℓ n u) + 1) * #(betaB1 G ℓ n u) := by rw [h1, h2]
  have hpeel := sum_induce_degree_le_of_subset_betaB1 (G := G) (ℓ := ℓ) (n := n) (u := u)
    (Finset.Subset.refl (betaB1 G ℓ n u))
  have hle : ∑ v ∈ betaB G ℓ n u, G.degree v ≤
      4 * ℓ * #(betaB1 G ℓ n u) + (#(betaA G ℓ n u) + 1) * #(betaB1 G ℓ n u) := by
    omega
  rw [← card_betaB_eq] at hle
  exact hle

end BetaLeNDegreeBounds

section AlgebraicBounds

private lemma quad_lt_of_endpoints {A B C L R x M : ℝ} (hA : 0 ≤ A) (hLx : L ≤ x) (hxR : x ≤ R)
    (hL : A * L ^ 2 + B * L + C < M) (hR : A * R ^ 2 + B * R + C < M) :
    A * x ^ 2 + B * x + C < M := by
  rcases eq_or_lt_of_le (hLx.trans hxR) with hLR | hLR
  · have hxL : x = L := le_antisymm (hxR.trans (le_of_eq hLR.symm)) hLx
    rwa [hxL]
  · have hpos : 0 < R - L := sub_pos.mpr hLR
    have hnonneg : 0 ≤ A * (R - L) * (x - L) * (R - x) := by
      have h1 : 0 ≤ x - L := sub_nonneg.mpr hLx
      have h2 : 0 ≤ R - x := sub_nonneg.mpr hxR
      positivity
    have hcomb : (R - x) * (A * L ^ 2 + B * L + C) + (x - L) * (A * R ^ 2 + B * R + C) <
        (R - L) * M := by
      have h1 : (R - x) * (A * L ^ 2 + B * L + C) ≤ (R - x) * M :=
        mul_le_mul_of_nonneg_left hL.le (sub_nonneg.mpr hxR)
      have h2 : (x - L) * (A * R ^ 2 + B * R + C) ≤ (x - L) * M :=
        mul_le_mul_of_nonneg_left hR.le (sub_nonneg.mpr hLx)
      by_cases hxL : L < x
      · have h2s : (x - L) * (A * R ^ 2 + B * R + C) < (x - L) * M :=
          mul_lt_mul_of_pos_left hR (sub_pos.mpr hxL)
        linarith
      · have hxR' : x < R := lt_of_le_of_lt (not_lt.mp hxL) hLR
        have h1s : (R - x) * (A * L ^ 2 + B * L + C) < (R - x) * M :=
          mul_lt_mul_of_pos_left hL (sub_pos.mpr hxR')
        linarith
    have hid : (R - L) * (A * x ^ 2 + B * x + C) + A * (R - L) * (x - L) * (R - x) =
        (R - x) * (A * L ^ 2 + B * L + C) + (x - L) * (A * R ^ 2 + B * R + C) := by
      ring
    nlinarith

private lemma case1_subcase1_high_delta {N L t Δ : ℝ} (ht_ge : 500 * L ≤ t) (ht_pos : 0 < t)
    (hL3 : 3 ≤ L) (hn_eq : N = t ^ 20) (hD1 : (6 * N + 4 * L + 1) / 4 ≤ Δ)
    (hΔ_le : Δ ≤ 2 * N) :
    5 / 2 * Δ ^ 2 + (-8 * L - 8 * N - 3 / 2) * Δ +
        (10 * L ^ 2 + 16 * L * N + 7 * L + 8 * N ^ 2 + 4 * N + 5 / 4) <
      2 * N ^ 2 + 2 * N := by
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have h1500 : (1500 : ℝ) ≤ t := by linarith
  have hL_lt : 10 * L ^ 2 + 7 * L + 5 / 4 < N := by
    have hL_t : L ≤ t := by linarith
    have ht3 : t ^ 3 ≤ t ^ 20 := pow_le_pow_right₀ ht1 (by decide)
    have hpow : 10 * t ^ 2 + 7 * t + 5 / 4 < t ^ 3 := by nlinarith [sq_nonneg t]
    have h1 : 10 * L ^ 2 ≤ 10 * t ^ 2 := by nlinarith
    rw [hn_eq]
    linarith
  have hleft_lt :
      5 / 2 * ((6 * N + 4 * L + 1) / 4) ^ 2 +
          (-8 * L - 8 * N - 3 / 2) * ((6 * N + 4 * L + 1) / 4) +
          (10 * L ^ 2 + 16 * L * N + 7 * L + 8 * N ^ 2 + 4 * N + 5 / 4) <
        2 * N ^ 2 + 2 * N := by
    have hdiff :
        (2 * N ^ 2 + 2 * N) -
          (5 / 2 * ((6 * N + 4 * L + 1) / 4) ^ 2 +
            (-8 * L - 8 * N - 3 / 2) * ((6 * N + 4 * L + 1) / 4) +
            (10 * L ^ 2 + 16 * L * N + 7 * L + 8 * N ^ 2 + 4 * N + 5 / 4)) =
          (3 * N ^ 2 - 28 * L * N - 36 * L ^ 2 + 3 * N - 38 * L - 33 / 4) / 8 := by ring
    have hL_t : L ≤ t / 500 := by linarith
    have hN_ge_t2 : t ^ 2 ≤ N := by rw [hn_eq]; exact pow_le_pow_right₀ ht1 (by decide)
    have ht19 : (1 : ℝ) ≤ t ^ 19 := one_le_pow₀ ht1
    have htN : t * N ≤ N ^ 2 / 1500 := by rw [hn_eq]; nlinarith [pow_nonneg ht_pos.le 20]
    have hLN : L * N ≤ N ^ 2 / 750000 := by
      have hN0 : 0 ≤ N := by rw [hn_eq]; positivity
      nlinarith
    have hN2 : 0 < N ^ 2 := by rw [hn_eq]; positivity
    have hN0 : 0 < N := by rw [hn_eq]; positivity
    have h1 : 36 * L ^ 2 + 38 * L + 33 / 4 < N := by nlinarith [sq_nonneg t]
    have h2 : 28 * L * N < 2 * N ^ 2 := by nlinarith
    linarith only [hdiff, h1, h2, hN2, hN0]
  have hright_lt :
      5 / 2 * (2 * N) ^ 2 + (-8 * L - 8 * N - 3 / 2) * (2 * N) +
          (10 * L ^ 2 + 16 * L * N + 7 * L + 8 * N ^ 2 + 4 * N + 5 / 4) <
        2 * N ^ 2 + 2 * N := by
    have hid :
        5 / 2 * (2 * N) ^ 2 + (-8 * L - 8 * N - 3 / 2) * (2 * N) +
            (10 * L ^ 2 + 16 * L * N + 7 * L + 8 * N ^ 2 + 4 * N + 5 / 4) =
          2 * N ^ 2 + N + (10 * L ^ 2 + 7 * L + 5 / 4) := by ring
    linarith
  exact quad_lt_of_endpoints (A := 5 / 2)
    (B := -8 * L - 8 * N - 3 / 2)
    (C := 10 * L ^ 2 + 16 * L * N + 7 * L + 8 * N ^ 2 + 4 * N + 5 / 4)
    (L := (6 * N + 4 * L + 1) / 4) (R := 2 * N) (x := Δ) (M := 2 * N ^ 2 + 2 * N)
    (by norm_num) hD1 hΔ_le hleft_lt hright_lt

private lemma case1_subcase1_low_delta {N L t : ℝ} (ht_ge : 500 * L ≤ t) (ht_pos : 0 < t)
    (hL3 : 3 ≤ L) (hn_eq : N = t ^ 20) (Δ : ℝ) :
    -(3 / 2 : ℝ) * Δ ^ 2 + Δ * (4 * N + 1 / 2) +
        (6 * L ^ 2 + 4 * L * N + 5 * L - N ^ 2 + N + 1) <
      2 * N ^ 2 + 2 * N := by
  have hmax_D : -(3 / 2 : ℝ) * Δ ^ 2 + Δ * (4 * N + 1 / 2) ≤ (4 * N + 1 / 2) ^ 2 / 6 := by
    nlinarith [sq_nonneg (Δ - (4 * N + 1 / 2) / 3)]
  have hdiff :
      (2 * N ^ 2 + 2 * N) -
        ((4 * N + 1 / 2) ^ 2 / 6 + (6 * L ^ 2 + 4 * L * N + 5 * L - N ^ 2 + N + 1)) =
        (N ^ 2 - 12 * L * N - 18 * L ^ 2 + N - 15 * L - 25 / 8) / 3 := by ring
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have h1500 : (1500 : ℝ) ≤ t := by linarith
  have hL_t : L ≤ t / 500 := by linarith
  have hN_ge_t2 : t ^ 2 ≤ N := by rw [hn_eq]; exact pow_le_pow_right₀ ht1 (by decide)
  have ht19 : (1 : ℝ) ≤ t ^ 19 := one_le_pow₀ ht1
  have htN : t * N ≤ N ^ 2 / 1500 := by rw [hn_eq]; nlinarith [pow_nonneg ht_pos.le 20]
  have h1 : 18 * L ^ 2 + 15 * L + 25 / 8 < N := by nlinarith [sq_nonneg t]
  have h2 : 12 * L * N < N ^ 2 := by
    have : 0 ≤ N := by rw [hn_eq]; positivity
    have hN2 : 0 < N ^ 2 := by rw [hn_eq]; positivity
    nlinarith
  linarith

private lemma case1_subcase2 {N L t Δ : ℝ} (ht_ge : 500 * L ≤ t) (ht_pos : 0 < t)
    (hL3 : 3 ≤ L) (hn_eq : N = t ^ 20) (hΔ_ge : N + t ^ 10 ≤ Δ) (hΔ_le : Δ ≤ 2 * N) :
    1 / 2 * Δ ^ 2 + (-4 * L - 2 * N - 1 / 2) * Δ +
        (8 * L ^ 2 + 10 * L * N + 6 * L + 7 / 2 * N ^ 2 + 5 / 2 * N + 9 / 8) <
      2 * N ^ 2 + 2 * N := by
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have h1500 : (1500 : ℝ) ≤ t := by linarith
  have hL_t : L ≤ t / 500 := by linarith
  have hleft_lt :
      1 / 2 * (N + t ^ 10) ^ 2 + (-4 * L - 2 * N - 1 / 2) * (N + t ^ 10) +
          (8 * L ^ 2 + 10 * L * N + 6 * L + 7 / 2 * N ^ 2 + 5 / 2 * N + 9 / 8) <
        2 * N ^ 2 + 2 * N := by
    have hid :
        (2 * N ^ 2 + 2 * N) -
          (1 / 2 * (N + t ^ 10) ^ 2 + (-4 * L - 2 * N - 1 / 2) * (N + t ^ 10) +
            (8 * L ^ 2 + 10 * L * N + 6 * L + 7 / 2 * N ^ 2 + 5 / 2 * N + 9 / 8)) =
          t ^ 30 - t ^ 20 / 2 - 6 * L * t ^ 20 + 4 * L * t ^ 10 + t ^ 10 / 2 -
            8 * L ^ 2 - 6 * L - 9 / 8 := by rw [hn_eq]; ring
    have h6L : 6 * L * t ^ 20 ≤ t ^ 21 := by
      have : 6 * L ≤ t := by linarith
      calc 6 * L * t ^ 20 ≤ t * t ^ 20 := by nlinarith [pow_nonneg ht_pos.le 20]
        _ = t ^ 21 := by ring
    have ht20_21 : t ^ 20 / 2 ≤ t ^ 21 := by nlinarith [pow_nonneg ht_pos.le 20]
    have hconst : 8 * L ^ 2 + 6 * L + 9 / 8 ≤ t ^ 21 := by
      have : L ≤ t := by linarith
      have ht2 : t ^ 2 ≤ t ^ 21 := pow_le_pow_right₀ ht1 (by decide)
      nlinarith [sq_nonneg t]
    have hbig : 3 * t ^ 21 < t ^ 30 := by
      have ht9 : 3 < t ^ 9 := by
        have ht2 : t ≤ t ^ 9 := le_self_pow₀ ht1 (by decide)
        linarith
      have ht21_pos : 0 < t ^ 21 := pow_pos ht_pos 21
      calc 3 * t ^ 21 < t ^ 9 * t ^ 21 := mul_lt_mul_of_pos_right ht9 ht21_pos
        _ = t ^ 30 := by ring
    have hpos4 : 0 ≤ 4 * L * t ^ 10 + t ^ 10 / 2 := by positivity
    linarith
  have hright_lt :
      1 / 2 * (2 * N) ^ 2 + (-4 * L - 2 * N - 1 / 2) * (2 * N) +
          (8 * L ^ 2 + 10 * L * N + 6 * L + 7 / 2 * N ^ 2 + 5 / 2 * N + 9 / 8) <
        2 * N ^ 2 + 2 * N := by
    have hid :
        (2 * N ^ 2 + 2 * N) -
          (1 / 2 * (2 * N) ^ 2 + (-4 * L - 2 * N - 1 / 2) * (2 * N) +
            (8 * L ^ 2 + 10 * L * N + 6 * L + 7 / 2 * N ^ 2 + 5 / 2 * N + 9 / 8)) =
          N ^ 2 / 2 - 2 * L * N + N / 2 - 8 * L ^ 2 - 6 * L - 9 / 8 := by ring
    have hN_ge_t2 : t ^ 2 ≤ N := by rw [hn_eq]; exact pow_le_pow_right₀ ht1 (by decide)
    have ht19 : (1 : ℝ) ≤ t ^ 19 := one_le_pow₀ ht1
    have htN : t * N ≤ N ^ 2 / 1500 := by rw [hn_eq]; nlinarith [pow_nonneg ht_pos.le 20]
    have h1 : 8 * L ^ 2 + 6 * L + 9 / 8 < N / 2 := by nlinarith [sq_nonneg t]
    have h2 : 2 * L * N < N ^ 2 / 2 := by
      have : 0 ≤ N := by rw [hn_eq]; positivity
      have hN2 : 0 < N ^ 2 := by rw [hn_eq]; positivity
      nlinarith
    linarith
  exact quad_lt_of_endpoints (A := 1 / 2)
    (B := -4 * L - 2 * N - 1 / 2)
    (C := 8 * L ^ 2 + 10 * L * N + 6 * L + 7 / 2 * N ^ 2 + 5 / 2 * N + 9 / 8)
    (L := N + t ^ 10) (R := 2 * N) (x := Δ) (M := 2 * N ^ 2 + 2 * N)
    (by norm_num) hΔ_ge hΔ_le hleft_lt hright_lt

private lemma case1_sum_algebraic_lt {a b c Δ N L t S1 S2 S3 : ℝ}
    (ht_ge : 500 * L ≤ t) (ht_pos : 0 < t) (hL3 : 3 ≤ L) (hn_eq : N = t ^ 20)
    (hΔ_ge : N + t ^ 10 ≤ Δ) (hΔ_le : Δ ≤ 2 * N) (haN : a ≤ N) (habc : a + b + c = 2 * N)
    (hS1 : S1 ≤ (c + 1) * (2 * Δ - c) / 2) (hS2 : S2 ≤ a * (2 * N - Δ + 2 * L))
    (hS3 : S3 ≤ 4 * L * b + (a + 1) * b) :
    S1 + S2 + S3 < 2 * N ^ 2 + 2 * N := by
  have hb_eq : b = 2 * N - c - a := by linarith only [habc]
  rw [hb_eq] at hS3
  set B : ℝ := 4 * N - Δ - c - 2 * L - 1
  have hS_comb : S1 + S2 + S3 ≤
      (c + 1) * (2 * Δ - c) / 2 + (4 * L + 1) * (2 * N - c) - a ^ 2 + a * B := by
    have hid :
        (c + 1) * (2 * Δ - c) / 2 + a * (2 * N - Δ + 2 * L) +
            (4 * L * (2 * N - c - a) + (a + 1) * (2 * N - c - a)) =
          (c + 1) * (2 * Δ - c) / 2 + (4 * L + 1) * (2 * N - c) -
            a ^ 2 + a * (4 * N - Δ - c - 2 * L - 1) := by ring
    linarith only [hS1, hS2, hS3, hid]
  by_cases hsub : B / 2 ≤ N
  · have hquad_a : -a ^ 2 + B * a ≤ B ^ 2 / 4 := by
      have hid : -a ^ 2 + B * a = B ^ 2 / 4 - (B / 2 - a) ^ 2 := by ring
      linarith only [hid, sq_nonneg (B / 2 - a)]
    have hS_step1 : S1 + S2 + S3 ≤
        (c + 1) * (2 * Δ - c) / 2 + (4 * L + 1) * (2 * N - c) + B ^ 2 / 4 := by
      linarith only [hS_comb, hquad_a]
    set c₀ : ℝ := 3 * Δ - 6 * L - 4 * N - 2
    have hS1_eq :
        (c + 1) * (2 * Δ - c) / 2 + (4 * L + 1) * (2 * N - c) + B ^ 2 / 4 =
          -(1 / 4 : ℝ) * (c - c₀) ^ 2 +
            (5 / 2 * Δ ^ 2 + (-8 * L - 8 * N - 3 / 2) * Δ +
              (10 * L ^ 2 + 16 * L * N + 7 * L + 8 * N ^ 2 + 4 * N + 5 / 4)) := by
      dsimp only [B, c₀]
      ring
    by_cases hc0 : 2 * N - Δ - 2 * L - 1 ≤ c₀
    · have hS1_c0 : S1 + S2 + S3 ≤
          5 / 2 * Δ ^ 2 + (-8 * L - 8 * N - 3 / 2) * Δ +
            (10 * L ^ 2 + 16 * L * N + 7 * L + 8 * N ^ 2 + 4 * N + 5 / 4) := by
        rw [hS1_eq] at hS_step1
        linarith only [hS_step1, sq_nonneg (c - c₀)]
      have hD1 : (6 * N + 4 * L + 1) / 4 ≤ Δ := by
        dsimp only [c₀] at hc0
        linarith only [hc0]
      exact hS1_c0.trans_lt (case1_subcase1_high_delta ht_ge ht_pos hL3 hn_eq hD1 hΔ_le)
    · have hc0_lt : c₀ < 2 * N - Δ - 2 * L - 1 := not_le.mp hc0
      have hc_low : 2 * N - Δ - 2 * L - 1 ≤ c := by
        dsimp only [B] at hsub
        linarith only [hsub]
      have hsq_le : (2 * N - Δ - 2 * L - 1 - c₀) ^ 2 ≤ (c - c₀) ^ 2 := by
        have h1 : 0 ≤ 2 * N - Δ - 2 * L - 1 - c₀ := by linarith only [hc0_lt]
        have h2 : 2 * N - Δ - 2 * L - 1 - c₀ ≤ c - c₀ := by linarith only [hc_low]
        exact pow_le_pow_left₀ h1 h2 2
      rw [hS1_eq] at hS_step1
      have hS1_clow : S1 + S2 + S3 ≤
          -(3 / 2 : ℝ) * Δ ^ 2 + Δ * (4 * N + 1 / 2) +
            (6 * L ^ 2 + 4 * L * N + 5 * L - N ^ 2 + N + 1) := by
        have hid :
            -(1 / 4 : ℝ) * (2 * N - Δ - 2 * L - 1 - c₀) ^ 2 +
                (5 / 2 * Δ ^ 2 + (-8 * L - 8 * N - 3 / 2) * Δ +
                  (10 * L ^ 2 + 16 * L * N + 7 * L + 8 * N ^ 2 + 4 * N + 5 / 4)) =
              -(3 / 2 : ℝ) * Δ ^ 2 + Δ * (4 * N + 1 / 2) +
                (6 * L ^ 2 + 4 * L * N + 5 * L - N ^ 2 + N + 1) := by
          dsimp only [c₀]
          ring
        linarith only [hS_step1, hsq_le, hid]
      exact hS1_clow.trans_lt (case1_subcase1_low_delta ht_ge ht_pos hL3 hn_eq Δ)
  · have hNB : N < B / 2 := not_le.mp hsub
    have hquad_a : -a ^ 2 + B * a ≤ -N ^ 2 + B * N := by
      have h1 : 0 ≤ N - a := by linarith only [haN]
      have h2 : 0 ≤ B - N - a := by linarith only [hNB, haN]
      have hid : (-N ^ 2 + B * N) - (-a ^ 2 + B * a) = (N - a) * (B - N - a) := by ring
      linarith only [hid, mul_nonneg h1 h2]
    have hS2 : S1 + S2 + S3 ≤
        (c + 1) * (2 * Δ - c) / 2 + (4 * L + 1) * (2 * N - c) - N ^ 2 + B * N := by
      linarith only [hS_comb, hquad_a]
    set c₂ : ℝ := Δ - N - 4 * L - 3 / 2
    have hS2_eq :
        (c + 1) * (2 * Δ - c) / 2 + (4 * L + 1) * (2 * N - c) - N ^ 2 + B * N =
          -(1 / 2 : ℝ) * (c - c₂) ^ 2 +
            (1 / 2 * Δ ^ 2 + (-4 * L - 2 * N - 1 / 2) * Δ +
              (8 * L ^ 2 + 10 * L * N + 6 * L + 7 / 2 * N ^ 2 + 5 / 2 * N + 9 / 8)) := by
      dsimp only [B, c₂]
      ring
    have hS2_max : S1 + S2 + S3 ≤
        1 / 2 * Δ ^ 2 + (-4 * L - 2 * N - 1 / 2) * Δ +
          (8 * L ^ 2 + 10 * L * N + 6 * L + 7 / 2 * N ^ 2 + 5 / 2 * N + 9 / 8) := by
      rw [hS2_eq] at hS2
      linarith only [hS2, sq_nonneg (c - c₂)]
    exact hS2_max.trans_lt (case1_subcase2 ht_ge ht_pos hL3 hn_eq hΔ_ge hΔ_le)

private lemma case2_sum_algebraic_lt {a c Δ N L t y₀ y₂ S1 S2 S3 S4 S5 : ℝ}
    (ht_ge : 500 * L ≤ t) (ht_pos : 0 < t) (hL3 : 3 ≤ L) (hn_eq : N = t ^ 20)
    (hΔ_ge : N + t ^ 10 ≤ Δ) (hΔ_le : Δ ≤ 2 * N) (haN_ge : N ≤ a) (haN_le : a ≤ N + t ^ 12)
    (hy0_le : y₀ ≤ 3 * L * t ^ 10 + 1) (hy2_le : y₂ ≤ 2 * N - c - a - y₀)
    (hca_or : c + 1 ≤ a ∨ (a = N ∧ c = N))
    (hS1 : S1 ≤ (c + 1) * (2 * Δ - c) / 2) (hS2 : S2 ≤ a * (2 * N - Δ + 2 * L))
    (hS3 : S3 ≤ 8 * L * t ^ 22) (hS4 : S4 ≤ y₀ * (a + 1) + 4 * L * N)
    (hS5 : 2 * S5 ≤ 2 * N * y₂ + (a - N) * (a - N + 1)) :
    S1 + S2 + (S3 + S4 + S5) < 2 * N ^ 2 + 2 * N := by
  set main : ℝ :=
    (c + 1) * (2 * Δ - c) / 2 + a * (2 * N - Δ) + N * (2 * N - c - a) +
      (a - N) * (a - N + 1) / 2
  set err : ℝ := 2 * a * L + 8 * L * t ^ 22 + 4 * L * N + y₀ * (a - N + 1)
  have hS_split : S1 + S2 + (S3 + S4 + S5) ≤ main + err := by
    have hN0 : 0 ≤ N := by rw [hn_eq]; positivity
    have hNY2 : N * y₂ ≤ N * (2 * N - c - a - y₀) := mul_le_mul_of_nonneg_left hy2_le hN0
    have hid :
        (c + 1) * (2 * Δ - c) / 2 + a * (2 * N - Δ + 2 * L) + 8 * L * t ^ 22 +
            (y₀ * (a + 1) + 4 * L * N) +
            (N * (2 * N - c - a - y₀) + (a - N) * (a - N + 1) / 2) =
          main + err := by
      dsimp only [main, err]
      ring
    linarith only [hS1, hS2, hS3, hS4, hS5, hNY2, hid]
  have herr_le : err ≤ 11 * L * t ^ 22 + 6 * L * t ^ 20 + 2 * L * t ^ 12 +
      3 * L * t ^ 10 + t ^ 12 + 1 := by
    have hL0 : 0 ≤ L := by linarith only [hL3]
    have ha_le_t : a ≤ t ^ 20 + t ^ 12 := by linarith only [haN_le, hn_eq]
    have han1_0 : 0 ≤ a - N + 1 := by linarith only [haN_ge]
    have h1 : 2 * a * L ≤ 2 * (t ^ 20 + t ^ 12) * L :=
      mul_le_mul_of_nonneg_right (by linarith only [ha_le_t]) hL0
    have h2 : y₀ * (a - N + 1) ≤ (3 * L * t ^ 10 + 1) * (t ^ 12 + 1) :=
      mul_le_mul hy0_le (by linarith only [haN_le]) han1_0 (by positivity)
    have h3 : 4 * L * N = 4 * L * t ^ 20 := by rw [hn_eq]
    have hexp :
        2 * (t ^ 20 + t ^ 12) * L + 8 * L * t ^ 22 + 4 * L * t ^ 20 +
            (3 * L * t ^ 10 + 1) * (t ^ 12 + 1) =
          11 * L * t ^ 22 + 6 * L * t ^ 20 + 2 * L * t ^ 12 +
            3 * L * t ^ 10 + t ^ 12 + 1 := by ring
    dsimp only [err]
    linarith only [h1, h2, h3, hexp]
  have hmain_le : main ≤
      2 * t ^ 40 - t ^ 30 + t ^ 24 / 2 + 2 * t ^ 20 + t ^ 12 / 2 + t ^ 10 / 2 + 1 / 8 := by
    rcases hca_or with hca | ⟨ha_eq, hc_eq⟩
    · have hD_coef : c - a + 1 ≤ 0 := by linarith only [hca]
      have hrearr : main =
          (c - a + 1) * Δ +
            (a ^ 2 / 2 + a / 2 - c ^ 2 / 2 - c * N - c / 2 + 5 / 2 * N ^ 2 - N / 2) := by
        dsimp only [main]
        ring
      have hmul := mul_le_mul_of_nonpos_right hΔ_ge hD_coef
      have hid2 :
          (c - a + 1) * (N + t ^ 10) +
              (a ^ 2 / 2 + a / 2 - c ^ 2 / 2 - c * N - c / 2 + 5 / 2 * N ^ 2 - N / 2) =
            a ^ 2 / 2 - a * N - a * t ^ 10 + a / 2 - c ^ 2 / 2 + c * (t ^ 10 - 1 / 2) +
              5 / 2 * N ^ 2 + N / 2 + t ^ 10 := by ring
      have hid3 : a ^ 2 / 2 - a * N - a * t ^ 10 + a / 2 =
          1 / 2 * a ^ 2 + (-N - t ^ 10 + 1 / 2) * a := by ring
      have hc_quad : -c ^ 2 / 2 + c * (t ^ 10 - 1 / 2) ≤ (t ^ 10 - 1 / 2) ^ 2 / 2 := by
        have hsq : 0 ≤ (c - (t ^ 10 - 1 / 2)) ^ 2 / 2 := by positivity
        have hid : (t ^ 10 - 1 / 2) ^ 2 / 2 - (c - (t ^ 10 - 1 / 2)) ^ 2 / 2 =
            -c ^ 2 / 2 + c * (t ^ 10 - 1 / 2) := by ring
        linarith only [hsq, hid]
      have hid_t : (t ^ 10 - 1 / 2) ^ 2 / 2 + t ^ 10 = (t ^ 10) ^ 2 / 2 + t ^ 10 / 2 + 1 / 8 := by
        ring
      have hleft_exact :
          1 / 2 * N ^ 2 + (-N - t ^ 10 + 1 / 2) * N +
              (5 / 2 * N ^ 2 + N / 2 + (t ^ 10) ^ 2 / 2 + t ^ 10 / 2 + 1 / 8) ≤
            2 * t ^ 40 - t ^ 30 + t ^ 24 / 2 + 2 * t ^ 20 + t ^ 12 / 2 + t ^ 10 / 2 + 1 / 8 := by
        have hid :
            1 / 2 * N ^ 2 + (-N - t ^ 10 + 1 / 2) * N +
                (5 / 2 * N ^ 2 + N / 2 + (t ^ 10) ^ 2 / 2 + t ^ 10 / 2 + 1 / 8) =
              2 * t ^ 40 - t ^ 30 + 3 / 2 * t ^ 20 + t ^ 10 / 2 + 1 / 8 := by rw [hn_eq]; ring
        have hpos : 0 ≤ t ^ 24 / 2 + t ^ 20 / 2 + t ^ 12 / 2 := by positivity
        linarith only [hid, hpos]
      have hright_exact :
          1 / 2 * (N + t ^ 12) ^ 2 + (-N - t ^ 10 + 1 / 2) * (N + t ^ 12) +
              (5 / 2 * N ^ 2 + N / 2 + (t ^ 10) ^ 2 / 2 + t ^ 10 / 2 + 1 / 8) ≤
            2 * t ^ 40 - t ^ 30 + t ^ 24 / 2 + 2 * t ^ 20 + t ^ 12 / 2 + t ^ 10 / 2 + 1 / 8 := by
        have hid :
            1 / 2 * (N + t ^ 12) ^ 2 + (-N - t ^ 10 + 1 / 2) * (N + t ^ 12) +
                (5 / 2 * N ^ 2 + N / 2 + (t ^ 10) ^ 2 / 2 + t ^ 10 / 2 + 1 / 8) =
              2 * t ^ 40 - t ^ 30 + t ^ 24 / 2 - t ^ 22 + 3 / 2 * t ^ 20 +
                t ^ 12 / 2 + t ^ 10 / 2 + 1 / 8 := by rw [hn_eq]; ring
        have hpos : 0 ≤ t ^ 22 + t ^ 20 / 2 := by positivity
        linarith only [hid, hpos]
      set M : ℝ :=
        2 * t ^ 40 - t ^ 30 + t ^ 24 / 2 + 2 * t ^ 20 + t ^ 12 / 2 + t ^ 10 / 2 + 1 / 8
      have hcomb :
          t ^ 12 * (1 / 2 * a ^ 2 + (-N - t ^ 10 + 1 / 2) * a +
              (5 / 2 * N ^ 2 + N / 2 + (t ^ 10) ^ 2 / 2 + t ^ 10 / 2 + 1 / 8)) +
            (1 / 2 : ℝ) * t ^ 12 * (a - N) * (N + t ^ 12 - a) =
          (N + t ^ 12 - a) * (1 / 2 * N ^ 2 + (-N - t ^ 10 + 1 / 2) * N +
              (5 / 2 * N ^ 2 + N / 2 + (t ^ 10) ^ 2 / 2 + t ^ 10 / 2 + 1 / 8)) +
            (a - N) * (1 / 2 * (N + t ^ 12) ^ 2 + (-N - t ^ 10 + 1 / 2) * (N + t ^ 12) +
              (5 / 2 * N ^ 2 + N / 2 + (t ^ 10) ^ 2 / 2 + t ^ 10 / 2 + 1 / 8)) := by ring
      have ht12_pos : 0 < t ^ 12 := pow_pos ht_pos 12
      have h1 : 0 ≤ (1 / 2 : ℝ) * t ^ 12 * (a - N) * (N + t ^ 12 - a) := by
        have := sub_nonneg.mpr haN_ge
        have := sub_nonneg.mpr haN_le
        positivity
      have h2 : (N + t ^ 12 - a) * (1 / 2 * N ^ 2 + (-N - t ^ 10 + 1 / 2) * N +
          (5 / 2 * N ^ 2 + N / 2 + (t ^ 10) ^ 2 / 2 + t ^ 10 / 2 + 1 / 8)) ≤
          (N + t ^ 12 - a) * M :=
        mul_le_mul_of_nonneg_left hleft_exact (sub_nonneg.mpr haN_le)
      have h3 : (a - N) * (1 / 2 * (N + t ^ 12) ^ 2 + (-N - t ^ 10 + 1 / 2) * (N + t ^ 12) +
          (5 / 2 * N ^ 2 + N / 2 + (t ^ 10) ^ 2 / 2 + t ^ 10 / 2 + 1 / 8)) ≤ (a - N) * M :=
        mul_le_mul_of_nonneg_left hright_exact (sub_nonneg.mpr haN_ge)
      have hM_sum : (N + t ^ 12 - a) * M + (a - N) * M = t ^ 12 * M := by ring
      have hmul2 : t ^ 12 * (1 / 2 * a ^ 2 + (-N - t ^ 10 + 1 / 2) * a +
          (5 / 2 * N ^ 2 + N / 2 + (t ^ 10) ^ 2 / 2 + t ^ 10 / 2 + 1 / 8)) ≤ t ^ 12 * M := by
        linarith only [hcomb, h1, h2, h3, hM_sum]
      have hquad := le_of_mul_le_mul_left hmul2 ht12_pos
      linarith only [hrearr, hmul, hid2, hid3, hc_quad, hid_t, hquad]
    · have hmain_eq : main = Δ + 3 / 2 * N ^ 2 - N / 2 := by
        dsimp only [main]
        rw [ha_eq, hc_eq]
        ring
      have hM_le : Δ + 3 / 2 * N ^ 2 - N / 2 ≤ 3 / 2 * t ^ 40 + 3 / 2 * t ^ 20 := by
        have hM_eq : 2 * N + 3 / 2 * N ^ 2 - N / 2 = 3 / 2 * t ^ 40 + 3 / 2 * t ^ 20 := by
          rw [hn_eq]; ring
        linarith only [hΔ_le, hM_eq]
      have ht1 : (1 : ℝ) ≤ t := by linarith only [ht_ge, hL3]
      have ht30_40 : t ^ 30 ≤ t ^ 40 / 2 := by
        have ht10_ge : (2 : ℝ) ≤ t ^ 10 := by
          have := pow_le_pow_right₀ ht1 (show 1 ≤ 10 by decide)
          linarith only [this, ht_ge, hL3]
        calc t ^ 30 = 1 * t ^ 30 := by ring
          _ ≤ (t ^ 10 / 2) * t ^ 30 :=
              mul_le_mul_of_nonneg_right (by linarith only [ht10_ge]) (pow_nonneg ht_pos.le 30)
          _ = t ^ 40 / 2 := by ring
      have hpos : 0 ≤ t ^ 24 / 2 + t ^ 20 / 2 + t ^ 12 / 2 + t ^ 10 / 2 + 1 / 8 := by positivity
      linarith only [hmain_eq, hM_le, ht30_40, hpos]
  have ht1 : (1 : ℝ) ≤ t := by linarith only [ht_ge, hL3]
  have h1500 : (1500 : ℝ) ≤ t := by linarith only [ht_ge, hL3]
  have h11L : 11 * L * t ^ 22 ≤ t ^ 23 := by
    have h11 : 11 * L ≤ t := by linarith only [ht_ge, hL3]
    calc 11 * L * t ^ 22 ≤ t * t ^ 22 := mul_le_mul_of_nonneg_right h11 (pow_nonneg ht_pos.le 22)
      _ = t ^ 23 := by ring
  have h6L : 6 * L * t ^ 20 ≤ t ^ 23 := by
    have h6 : 6 * L ≤ t := by linarith only [ht_ge, hL3]
    have ht20 : t ^ 20 ≤ t ^ 22 := pow_le_pow_right₀ ht1 (by decide)
    calc 6 * L * t ^ 20 ≤ t * t ^ 20 := mul_le_mul_of_nonneg_right h6 (pow_nonneg ht_pos.le 20)
      _ ≤ t * t ^ 22 := mul_le_mul_of_nonneg_left ht20 ht_pos.le
      _ = t ^ 23 := by ring
  have hrem : 2 * L * t ^ 12 + 3 * L * t ^ 10 + t ^ 12 + 1 + t ^ 12 / 2 + t ^ 10 / 2 + 1 / 8 ≤
      t ^ 23 := by
    have h2L : 2 * L ≤ t := by linarith only [ht_ge, hL3]
    have h3L : 3 * L ≤ t := by linarith only [ht_ge, hL3]
    have ht13 : t ^ 13 ≤ t ^ 22 := pow_le_pow_right₀ ht1 (by decide)
    have ht12 : t ^ 12 ≤ t ^ 22 := pow_le_pow_right₀ ht1 (by decide)
    have ht11 : t ^ 11 ≤ t ^ 22 := pow_le_pow_right₀ ht1 (by decide)
    have ht10 : t ^ 10 ≤ t ^ 22 := pow_le_pow_right₀ ht1 (by decide)
    have ht0 : (1 : ℝ) ≤ t ^ 22 := one_le_pow₀ ht1
    have hA : 2 * L * t ^ 12 ≤ t ^ 22 := by
      calc 2 * L * t ^ 12 ≤ t * t ^ 12 :=
            mul_le_mul_of_nonneg_right h2L (pow_nonneg ht_pos.le 12)
        _ = t ^ 13 := by ring
        _ ≤ t ^ 22 := ht13
    have hB : 3 * L * t ^ 10 ≤ t ^ 22 := by
      calc 3 * L * t ^ 10 ≤ t * t ^ 10 :=
            mul_le_mul_of_nonneg_right h3L (pow_nonneg ht_pos.le 10)
        _ = t ^ 11 := by ring
        _ ≤ t ^ 22 := ht11
    have h6t22 : 6 * t ^ 22 ≤ t ^ 23 := by
      calc 6 * t ^ 22 ≤ t * t ^ 22 :=
            mul_le_mul_of_nonneg_right (by linarith only [h1500]) (pow_nonneg ht_pos.le 22)
        _ = t ^ 23 := by ring
    linarith only [hA, hB, ht12, ht10, ht0, h6t22]
  have ht24 : t ^ 24 / 2 < t ^ 30 / 2 := by
    have ht6 : 1 < t ^ 6 := by
      have : t ≤ t ^ 6 := le_self_pow₀ ht1 (by decide)
      linarith only [this, h1500]
    have h24 : 0 < t ^ 24 := pow_pos ht_pos 24
    have h1 : t ^ 24 < t ^ 30 := by
      calc t ^ 24 = 1 * t ^ 24 := by ring
        _ < t ^ 6 * t ^ 24 := mul_lt_mul_of_pos_right ht6 h24
        _ = t ^ 30 := by ring
    linarith only [h1]
  have h3t23 : 3 * t ^ 23 < t ^ 30 / 2 := by
    have ht7 : 6 < t ^ 7 := by
      have : t ≤ t ^ 7 := le_self_pow₀ ht1 (by decide)
      linarith only [this, h1500]
    have h23 : 0 < t ^ 23 := pow_pos ht_pos 23
    have h1 : 6 * t ^ 23 < t ^ 30 := by
      calc 6 * t ^ 23 < t ^ 7 * t ^ 23 := mul_lt_mul_of_pos_right ht7 h23
        _ = t ^ 30 := by ring
    linarith only [h1]
  have hgoal_eq : (2 : ℝ) * N ^ 2 + 2 * N = 2 * t ^ 40 + 2 * t ^ 20 := by
    rw [hn_eq]
    ring
  rw [hgoal_eq]
  linarith only [hS_split, herr_le, hmain_le, h11L, h6L, hrem, ht24, h3t23]

end AlgebraicBounds

section CaseOne

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Case 1 (`arXiv:2605.03825`, Section 4)**: if `a < n` under the standing hypotheses of
Section 4, then `∑ v, G.degree v < 2 * n^2 + 2 * n`, yielding `False`. -/
theorem beta_le_n_case1 {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u : V}
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n) (hV : Fintype.card V = 2 * n + 1)
    (hE : n ^ 2 + n ≤ #G.edgeFinset) (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hβ : maxDupDegree G ≤ n) (hu : G.degree u = G.maxDegree)
    (ha_lt : #(betaA G ℓ n u) < n) : False := by
  rw [thresholdPoly_eq] at hn
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have ht_ge : 500 * (ℓ : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
    have h := nat_le_rpow_inv_twenty hn
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    exact h
  have ht_pos : 0 < (n : ℝ) ^ (1 / 20 : ℝ) := by linarith
  have hn_eq : (n : ℝ) = ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 20 := by
    have h := rpow_div_twenty_eq (n := n) 20
    rw [show ((20 : ℕ) : ℝ) / 20 = 1 by norm_num, Real.rpow_one] at h
    exact h
  have hsqrt_eq : Real.sqrt (n : ℝ) = ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 10 := by
    rw [sqrt_eq_rpow_ten_div_twenty]
    have h := rpow_div_twenty_eq (n := n) 10
    rw [show ((10 : ℕ) : ℝ) = (10 : ℝ) by norm_num] at h
    exact h
  have hn2 : 2 ≤ n := by
    have h1 : 2 ≤ 500 * ℓ := by omega
    exact (h1.trans (Nat.le_self_pow (by decide) _)).trans hn
  have hΔ_ge : (n : ℝ) + ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 10 ≤ (G.maxDegree : ℝ) := by
    rw [← hsqrt_eq]
    exact claim_maxDegree_ge_add_sqrt hn2 hV hE hβ
  have hΔ_le : (G.maxDegree : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast maxDegree_le_two_mul hV
  have hS_low : (2 : ℝ) * (n : ℝ) ^ 2 + 2 * (n : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hNat : 2 * n ^ 2 + 2 * n ≤ ∑ v : V, G.degree v := by omega
    have hR : ((2 * n ^ 2 + 2 * n : ℕ) : ℝ) ≤ ((∑ v : V, G.degree v : ℕ) : ℝ) := by
      exact_mod_cast hNat
    simpa [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hR
  have haN : (#(betaA G ℓ n u) : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha_lt.le
  have habc : (#(betaA G ℓ n u) : ℝ) + (#(betaB G ℓ n u) : ℝ) + (#(betaC G ℓ n u) : ℝ) =
      2 * (n : ℝ) := by
    have hR : ((#(betaA G ℓ n u) + #(betaB G ℓ n u) + #(betaC G ℓ n u) : ℕ) : ℝ) =
        ((2 * n : ℕ) : ℝ) := by exact_mod_cast card_betaA_add_betaB_add_betaC hV
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hR
  have hS_parts : ∑ v : V, (G.degree v : ℝ) =
      ∑ v ∈ insert u (betaC G ℓ n u), (G.degree v : ℝ) +
      ∑ v ∈ betaA G ℓ n u, (G.degree v : ℝ) +
      ∑ v ∈ betaB G ℓ n u, (G.degree v : ℝ) := by
    have hR := congrArg (Nat.cast (R := ℝ)) (sum_degrees_eq_parts G ℓ n u)
    simpa [Nat.cast_sum, Nat.cast_add] using hR
  have hCu : ∑ v ∈ insert u (betaC G ℓ n u), (G.degree v : ℝ) ≤
      ((#(betaC G ℓ n u) : ℝ) + 1) * (2 * (G.maxDegree : ℝ) - (#(betaC G ℓ n u) : ℝ)) / 2 := by
    have h := sum_degree_insert_u_betaC_le hℓ hV hu hfree
    linarith
  have hA : ∑ v ∈ betaA G ℓ n u, (G.degree v : ℝ) ≤
      (#(betaA G ℓ n u) : ℝ) * (2 * (n : ℝ) - (G.maxDegree : ℝ) + 2 * (ℓ : ℝ)) := by
    have hNat : ∑ v ∈ betaA G ℓ n u, G.degree v ≤
        #(betaA G ℓ n u) * (2 * n - G.maxDegree + 2 * ℓ) := by
      calc ∑ v ∈ betaA G ℓ n u, G.degree v
          ≤ ∑ _ ∈ betaA G ℓ n u, (2 * n - G.maxDegree + 2 * ℓ) :=
              Finset.sum_le_sum fun v hv ↦ degree_le_of_mem_betaA hv
        _ = #(betaA G ℓ n u) * (2 * n - G.maxDegree + 2 * ℓ) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hR : ((∑ v ∈ betaA G ℓ n u, G.degree v : ℕ) : ℝ) ≤
        ((#(betaA G ℓ n u) * (2 * n - G.maxDegree + 2 * ℓ) : ℕ) : ℝ) := by
      exact_mod_cast hNat
    have hΔ_le_nat : G.maxDegree ≤ 2 * n := maxDegree_le_two_mul hV
    simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_sub hΔ_le_nat] using hR
  have hB : ∑ v ∈ betaB G ℓ n u, (G.degree v : ℝ) ≤
      4 * (ℓ : ℝ) * (#(betaB G ℓ n u) : ℝ) +
        ((#(betaA G ℓ n u) : ℝ) + 1) * (#(betaB G ℓ n u) : ℝ) := by
    have hNat := sum_degree_betaB_le (G := G) (ℓ := ℓ) (n := n) (u := u)
    have hR : ((∑ v ∈ betaB G ℓ n u, G.degree v : ℕ) : ℝ) ≤
        ((4 * ℓ * #(betaB G ℓ n u) + (#(betaA G ℓ n u) + 1) * #(betaB G ℓ n u) : ℕ) : ℝ) := by
      exact_mod_cast hNat
    simpa [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hR
  have hlt := case1_sum_algebraic_lt ht_ge ht_pos hℓR hn_eq hΔ_ge hΔ_le haN habc hCu hA hB
  linarith

end CaseOne

section CaseTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Case 2 (`arXiv:2605.03825`, Section 4)**: if `n ≤ a` under the standing hypotheses of
Section 4, then `∑ v, G.degree v < 2 * n^2 + 2 * n`, yielding `False`. -/
theorem beta_le_n_case2 {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ} {u : V}
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n) (hV : Fintype.card V = 2 * n + 1)
    (hE : n ^ 2 + n ≤ #G.edgeFinset) (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hβ : maxDupDegree G ≤ n) (hu : G.degree u = G.maxDegree)
    (ha_ge : n ≤ #(betaA G ℓ n u)) : False := by
  have ha_up : (#(betaA G ℓ n u) : ℝ) ≤ (n : ℝ) + (n : ℝ) ^ ((12 : ℝ) / 20) :=
    claim_a_le hℓ hn hV hE hβ
  rw [thresholdPoly_eq] at hn
  have hℓR : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have ht_ge : 500 * (ℓ : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := by
    have h := nat_le_rpow_inv_twenty hn
    rw [Nat.cast_mul, Nat.cast_ofNat] at h
    exact h
  have ht_pos : 0 < (n : ℝ) ^ (1 / 20 : ℝ) := by linarith
  have hn_eq : (n : ℝ) = ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 20 := by
    have h := rpow_div_twenty_eq (n := n) 20
    rw [show ((20 : ℕ) : ℝ) / 20 = 1 by norm_num, Real.rpow_one] at h
    exact h
  have hsqrt_eq : Real.sqrt (n : ℝ) = ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 10 := by
    rw [sqrt_eq_rpow_ten_div_twenty]
    have h := rpow_div_twenty_eq (n := n) 10
    rw [show ((10 : ℕ) : ℝ) = (10 : ℝ) by norm_num] at h
    exact h
  have h12_eq : (n : ℝ) ^ ((12 : ℝ) / 20) = ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 12 := by
    have h := rpow_div_twenty_eq (n := n) 12
    rw [show ((12 : ℕ) : ℝ) = (12 : ℝ) by norm_num] at h
    exact h
  have h22_eq : (n : ℝ) ^ ((22 : ℝ) / 20) = ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 22 := by
    have h := rpow_div_twenty_eq (n := n) 22
    rw [show ((22 : ℕ) : ℝ) = (22 : ℝ) by norm_num] at h
    exact h
  have hn2 : 2 ≤ n := by
    have h1 : 2 ≤ 500 * ℓ := by omega
    exact (h1.trans (Nat.le_self_pow (by decide) _)).trans hn
  have hΔ_ge : (n : ℝ) + ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 10 ≤ (G.maxDegree : ℝ) := by
    rw [← hsqrt_eq]
    exact claim_maxDegree_ge_add_sqrt hn2 hV hE hβ
  have hΔ_le : (G.maxDegree : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast maxDegree_le_two_mul hV
  have hS_low : (2 : ℝ) * (n : ℝ) ^ 2 + 2 * (n : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hNat : 2 * n ^ 2 + 2 * n ≤ ∑ v : V, G.degree v := by omega
    have hR : ((2 * n ^ 2 + 2 * n : ℕ) : ℝ) ≤ ((∑ v : V, G.degree v : ℕ) : ℝ) := by
      exact_mod_cast hNat
    simpa [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hR
  have habc_nat : #(betaA G ℓ n u) + #(betaB G ℓ n u) + #(betaC G ℓ n u) = 2 * n :=
    card_betaA_add_betaB_add_betaC hV
  have hb_le_n : #(betaB G ℓ n u) ≤ n := by omega
  have hb1_le_n : #(betaB1 G ℓ n u) ≤ n := by
    rw [← card_betaB_eq]
    exact hb_le_n
  -- Partition `B₁` into `Z₁` and `Y₁ = B₁ \ Z₁`, then `Y₁` into `Y₀` and `Y₂`.
  let Y1 : Finset ↥(betaV1 G ℓ n u : Set V) := betaB1 G ℓ n u \ betaZ1 G ℓ n u
  let Y0 : Finset ↥(betaV1 G ℓ n u : Set V) := Y1.filter fun v ↦ #(betaA G ℓ n u) + 1 ≤ G.degree v.1
  let Y2 : Finset ↥(betaV1 G ℓ n u : Set V) :=
    Y1.filter fun v ↦ ¬ (#(betaA G ℓ n u) + 1 ≤ G.degree v.1)
  have hZ1_sub : betaZ1 G ℓ n u ⊆ betaB1 G ℓ n u := fun v hv ↦ (mem_betaZ1_iff.mp hv).1
  have hY1_sub : Y1 ⊆ betaB1 G ℓ n u := Finset.sdiff_subset
  have hY0_sub : Y0 ⊆ betaB1 G ℓ n u := (Finset.filter_subset _ _).trans hY1_sub
  have hB1_split : ∑ v ∈ betaB1 G ℓ n u, G.degree v.1 =
      ∑ v ∈ betaZ1 G ℓ n u, G.degree v.1 +
        ∑ v ∈ Y0, G.degree v.1 + ∑ v ∈ Y2, G.degree v.1 := by
    have hdisj_ZY : Disjoint (betaZ1 G ℓ n u) Y1 := disjoint_sdiff_self_right
    have hunion_ZY : betaZ1 G ℓ n u ∪ Y1 = betaB1 G ℓ n u :=
      Finset.union_sdiff_of_subset hZ1_sub
    have hsum1 : ∑ v ∈ betaB1 G ℓ n u, G.degree v.1 =
        ∑ v ∈ betaZ1 G ℓ n u, G.degree v.1 + ∑ v ∈ Y1, G.degree v.1 := by
      rw [← hunion_ZY, Finset.sum_union hdisj_ZY]
    have hsum2 : ∑ v ∈ Y1, G.degree v.1 =
        ∑ v ∈ Y0, G.degree v.1 + ∑ v ∈ Y2, G.degree v.1 := by
      simpa [Y0, Y2] using
        (Finset.sum_filter_add_sum_filter_not Y1 (fun v ↦ #(betaA G ℓ n u) + 1 ≤ G.degree v.1)
          (fun v ↦ G.degree v.1)).symm
    omega
  have hB_eq_B1 := sum_degree_betaB_eq G ℓ n u
  have hY0_inj : Set.InjOn (fun v : ↥(betaV1 G ℓ n u : Set V) ↦ G.degree v.1) (Y0 : Set _) := by
    have hdup := (exists_two_eq_maxDupDegree (G := G) (by omega : 1 ≤ n) hV).2
    intro x hx y hy hdeg
    by_contra hne
    have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hval_gt : maxDupDegree G < G.degree x.1 := by omega
    have hsub : ({x.1, y.1} : Finset V) ⊆
        Finset.univ.filter fun w : V ↦ G.degree w = G.degree x.1 := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simp
      · rw [Finset.mem_singleton] at hw
        subst hw
        simp [hdeg]
    have hpair : ({x.1, y.1} : Finset V).card = 2 := Finset.card_pair fun h ↦ hne (Subtype.ext h)
    have h1 := hdup (G.degree x.1) hval_gt
    have h2 := Finset.card_le_card hsub
    omega
  have hsum_Z_real : ∑ v ∈ betaZ1 G ℓ n u, (G.degree v.1 : ℝ) ≤
      8 * (ℓ : ℝ) * ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 22 := by
    have hNat : ∑ v ∈ betaZ1 G ℓ n u, G.degree v.1 ≤ #(betaZ1 G ℓ n u) * (2 * n) := by
      calc ∑ v ∈ betaZ1 G ℓ n u, G.degree v.1
          ≤ ∑ _ ∈ betaZ1 G ℓ n u, G.maxDegree :=
              Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v.1
        _ ≤ ∑ _ ∈ betaZ1 G ℓ n u, (2 * n) :=
            Finset.sum_le_sum fun _ _ ↦ maxDegree_le_two_mul hV
        _ = #(betaZ1 G ℓ n u) * (2 * n) := by rw [Finset.sum_const, smul_eq_mul]
    have hR : ∑ v ∈ betaZ1 G ℓ n u, (G.degree v.1 : ℝ) ≤
        (#(betaZ1 G ℓ n u) : ℝ) * (2 * (n : ℝ)) := by
      have h := Nat.cast_le (α := ℝ) |>.mpr hNat
      simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using h
    have hZ := card_betaZ1_le (G := G) (ℓ := ℓ) (n := n) (u := u)
    have hb_rpow : (#(betaB1 G ℓ n u) : ℝ) ^ ((2 : ℝ) / 20) ≤ (n : ℝ) ^ ((2 : ℝ) / 20) := by
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num)
      exact_mod_cast hb1_le_n
    have hn_mul : (n : ℝ) ^ ((2 : ℝ) / 20) * (n : ℝ) = (n : ℝ) ^ ((22 : ℝ) / 20) := by
      have h := rpow_div_twenty_mul (n := n) 2 20
      rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num,
        show ((20 : ℕ) : ℝ) / 20 = 1 by norm_num, Real.rpow_one,
        show ((2 + 20 : ℕ) : ℝ) = (22 : ℝ) by norm_num] at h
      exact h
    have hZ_n : (#(betaZ1 G ℓ n u) : ℝ) ≤ 4 * (ℓ : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 20) :=
      hZ.trans (mul_le_mul_of_nonneg_left hb_rpow (by positivity))
    calc ∑ v ∈ betaZ1 G ℓ n u, (G.degree v.1 : ℝ)
        ≤ (#(betaZ1 G ℓ n u) : ℝ) * (2 * (n : ℝ)) := hR
      _ ≤ (4 * (ℓ : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 20)) * (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hZ_n (by positivity)
      _ = 8 * (ℓ : ℝ) * ((n : ℝ) ^ ((2 : ℝ) / 20) * (n : ℝ)) := by ring
      _ = 8 * (ℓ : ℝ) * ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 22 := by rw [hn_mul, h22_eq]
  have hy0_sq_le : #Y0 * (#Y0 - 1) ≤ 8 * ℓ * n := by
    have hinj_sub :
        Set.InjOn (fun v : ↥(betaV1 G ℓ n u : Set V) ↦ G.degree v.1 - (#(betaA G ℓ n u) + 1))
          (Y0 : Set _) := by
      intro x hx y hy heq
      have hdeg : G.degree x.1 = G.degree y.1 := by
        dsimp only at heq
        have hx' : #(betaA G ℓ n u) + 1 ≤ G.degree x.1 :=
          (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        have hy' : #(betaA G ℓ n u) + 1 ≤ G.degree y.1 :=
          (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        omega
      exact hY0_inj hx hy hdeg
    have hlow := card_mul_pred_le_two_mul_sum_of_injOn Y0
      (fun v ↦ G.degree v.1 - (#(betaA G ℓ n u) + 1)) hinj_sub
    have hdiff_le : ∑ v ∈ Y0, (G.degree v.1 - (#(betaA G ℓ n u) + 1)) ≤
        ∑ v ∈ Y0, (G.induce (betaV1 G ℓ n u : Set V)).degree v := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hv_deg := degree_le_induce_degree_add v
      have hv_mem : #(betaA G ℓ n u) + 1 ≤ G.degree v.1 := (Finset.mem_filter.mp hv).2
      omega
    have hpeel := sum_induce_degree_le_of_subset_betaB1 hY0_sub
    have h4 : 4 * ℓ * #(betaB1 G ℓ n u) ≤ 4 * ℓ * n := Nat.mul_le_mul_left _ hb1_le_n
    calc #Y0 * (#Y0 - 1)
        ≤ 2 * ∑ v ∈ Y0, (G.degree v.1 - (#(betaA G ℓ n u) + 1)) := hlow
      _ ≤ 2 * ∑ v ∈ Y0, (G.induce (betaV1 G ℓ n u : Set V)).degree v :=
          Nat.mul_le_mul_left 2 hdiff_le
      _ ≤ 2 * (4 * ℓ * #(betaB1 G ℓ n u)) := Nat.mul_le_mul_left 2 hpeel
      _ ≤ 2 * (4 * ℓ * n) := Nat.mul_le_mul_left 2 h4
      _ = 8 * ℓ * n := by ring
  have hy0_le_real : (#Y0 : ℝ) ≤ 3 * (ℓ : ℝ) * ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 10 + 1 := by
    by_cases hy0_zero : #Y0 = 0
    · rw [hy0_zero, Nat.cast_zero]
      positivity
    · have hsq_nat : (#Y0 - 1) * (#Y0 - 1) ≤ 8 * ℓ * n :=
        (Nat.mul_le_mul_right _ (Nat.sub_le _ 1)).trans hy0_sq_le
      have hsq_real : ((#Y0 : ℝ) - 1) ^ 2 ≤ (3 * (ℓ : ℝ) * ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 10) ^ 2 := by
        have hR : (((#Y0 - 1) * (#Y0 - 1) : ℕ) : ℝ) ≤ ((8 * ℓ * n : ℕ) : ℝ) := by
          exact_mod_cast hsq_nat
        have h1 : ((#Y0 - 1 : ℕ) : ℝ) = (#Y0 : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.pos_of_ne_zero hy0_zero)]
          simp
        rw [Nat.cast_mul, h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hR
        set t : ℝ := (n : ℝ) ^ (1 / 20 : ℝ)
        have hn_t20 : (n : ℝ) = (t ^ 10) ^ 2 := by
          calc (n : ℝ) = t ^ 20 := hn_eq
            _ = (t ^ 10) ^ 2 := by ring
        have h8_le : 8 * (ℓ : ℝ) ≤ 9 * (ℓ : ℝ) ^ 2 := by nlinarith only [hℓR]
        have hprod : 8 * (ℓ : ℝ) * (n : ℝ) ≤ (3 * (ℓ : ℝ) * t ^ 10) ^ 2 := by
          calc 8 * (ℓ : ℝ) * (n : ℝ) = 8 * (ℓ : ℝ) * (t ^ 10) ^ 2 := by rw [hn_t20]
            _ ≤ (9 * (ℓ : ℝ) ^ 2) * (t ^ 10) ^ 2 :=
                mul_le_mul_of_nonneg_right h8_le (sq_nonneg _)
            _ = (3 * (ℓ : ℝ) * t ^ 10) ^ 2 := by ring
        have hsq_eq : ((#Y0 : ℝ) - 1) ^ 2 = ((#Y0 : ℝ) - 1) * ((#Y0 : ℝ) - 1) := by ring
        linarith only [hR, hprod, hsq_eq]
      have hnonneg : 0 ≤ 3 * (ℓ : ℝ) * ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 10 := by positivity
      have hle : (#Y0 : ℝ) - 1 ≤ 3 * (ℓ : ℝ) * ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 10 := by
        have hsq_diff : ((#Y0 : ℝ) - 1 - 3 * (ℓ : ℝ) * ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 10) *
            ((#Y0 : ℝ) - 1 + 3 * (ℓ : ℝ) * ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 10) ≤ 0 := by
          linarith only [hsq_real, sq ((#Y0 : ℝ) - 1),
            sq (3 * (ℓ : ℝ) * ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 10)]
        by_contra hgt
        push Not at hgt
        have hpos_diff : 0 < (#Y0 : ℝ) - 1 - 3 * (ℓ : ℝ) * ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 10 := by
          linarith only [hgt]
        have hpos_sum : 0 < (#Y0 : ℝ) - 1 + 3 * (ℓ : ℝ) * ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 10 := by
          linarith only [hgt, hnonneg]
        have hprod_pos := mul_pos hpos_diff hpos_sum
        linarith only [hsq_diff, hprod_pos]
      linarith only [hle]
  have hsum_Y0_real : ∑ v ∈ Y0, (G.degree v.1 : ℝ) ≤
      (#Y0 : ℝ) * ((#(betaA G ℓ n u) : ℝ) + 1) + 4 * (ℓ : ℝ) * (n : ℝ) := by
    have hNat : ∑ v ∈ Y0, G.degree v.1 ≤ #Y0 * (#(betaA G ℓ n u) + 1) + 4 * ℓ * n := by
      have h1 : ∑ v ∈ Y0, G.degree v.1 ≤
          ∑ v ∈ Y0, ((G.induce (betaV1 G ℓ n u : Set V)).degree v + (#(betaA G ℓ n u) + 1)) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have := degree_le_induce_degree_add v
        omega
      have h2 : ∑ v ∈ Y0,
          ((G.induce (betaV1 G ℓ n u : Set V)).degree v + (#(betaA G ℓ n u) + 1)) =
          ∑ v ∈ Y0, (G.induce (betaV1 G ℓ n u : Set V)).degree v +
            #Y0 * (#(betaA G ℓ n u) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hpeel := sum_induce_degree_le_of_subset_betaB1 hY0_sub
      have h4 : 4 * ℓ * #(betaB1 G ℓ n u) ≤ 4 * ℓ * n := Nat.mul_le_mul_left _ hb1_le_n
      omega
    have hR := Nat.cast_le (α := ℝ) |>.mpr hNat
    simpa [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hR
  have hsum_Y2_real : 2 * ∑ v ∈ Y2, (G.degree v.1 : ℝ) ≤
      2 * (n : ℝ) * (#Y2 : ℝ) +
        ((#(betaA G ℓ n u) : ℝ) - (n : ℝ)) * ((#(betaA G ℓ n u) : ℝ) - (n : ℝ) + 1) := by
    have hdup := (exists_two_eq_maxDupDegree (G := G) (by omega : 1 ≤ n) hV).2
    have hfib : ∀ k : ℕ, n < k → k ≤ #(betaA G ℓ n u) →
        (Y2.filter fun v ↦ G.degree v.1 = k).card ≤ 1 := by
      intro k hk _
      have hk_gt : maxDupDegree G < k := lt_of_le_of_lt hβ hk
      have him_sub : (Y2.filter fun v ↦ G.degree v.1 = k).map (Function.Embedding.subtype _) ⊆
          Finset.univ.filter fun w : V ↦ G.degree w = k := by
        intro w hw
        rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
      calc (Y2.filter fun v ↦ G.degree v.1 = k).card
          = ((Y2.filter fun v ↦ G.degree v.1 = k).map (Function.Embedding.subtype _)).card :=
              (Finset.card_map _).symm
        _ ≤ (Finset.univ.filter fun w : V ↦ G.degree w = k).card := Finset.card_le_card him_sub
        _ ≤ 1 := hdup k hk_gt
    have hM : ∀ v ∈ Y2, G.degree v.1 ≤ #(betaA G ℓ n u) := by
      intro v hv
      have := (Finset.mem_filter.mp hv).2
      omega
    have hNat := sum_le_of_card_fiber_le Y2 (fun v ↦ G.degree v.1) (t := n)
      (M := #(betaA G ℓ n u)) (m := 1) hM hfib
    rw [one_mul] at hNat
    have h2Nat : 2 * ∑ v ∈ Y2, G.degree v.1 ≤
        2 * (n * #Y2) + (#(betaA G ℓ n u) - n) * (#(betaA G ℓ n u) - n + 1) := by
      have hIoc := two_mul_sum_Ioc_sub n #(betaA G ℓ n u)
      omega
    have hR := Nat.cast_le (α := ℝ) |>.mpr h2Nat
    simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_sub ha_ge] at hR
    linarith
  have hY0_add_Y2 : #Y0 + #Y2 ≤ #(betaB G ℓ n u) := by
    have hdisj : Disjoint Y0 Y2 := by
      refine Finset.disjoint_left.mpr fun v hv0 hv2 ↦ ?_
      exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv0).2
    have hunion : Y0 ∪ Y2 = Y1 := Finset.filter_union_filter_not_eq _ _
    have hsub : Y1 ⊆ betaB1 G ℓ n u := Finset.sdiff_subset
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_betaB_eq]
    exact Finset.card_le_card hsub
  have haN_ge : (n : ℝ) ≤ (#(betaA G ℓ n u) : ℝ) := by exact_mod_cast ha_ge
  have haN_le : (#(betaA G ℓ n u) : ℝ) ≤ (n : ℝ) + ((n : ℝ) ^ (1 / 20 : ℝ)) ^ 12 := by
    rw [← h12_eq]
    exact ha_up
  have hy2_le : (#Y2 : ℝ) ≤ 2 * (n : ℝ) - (#(betaC G ℓ n u) : ℝ) - (#(betaA G ℓ n u) : ℝ) -
      (#Y0 : ℝ) := by
    have hNat : #Y0 + #Y2 + #(betaA G ℓ n u) + #(betaC G ℓ n u) ≤ 2 * n := by omega
    have hR : ((#Y0 + #Y2 + #(betaA G ℓ n u) + #(betaC G ℓ n u) : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
      exact_mod_cast hNat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hR
    linarith
  have hca_or : (#(betaC G ℓ n u) : ℝ) + 1 ≤ (#(betaA G ℓ n u) : ℝ) ∨
      ((#(betaA G ℓ n u) : ℝ) = (n : ℝ) ∧ (#(betaC G ℓ n u) : ℝ) = (n : ℝ)) := by
    by_cases hca : #(betaC G ℓ n u) + 1 ≤ #(betaA G ℓ n u)
    · left
      have hR : ((#(betaC G ℓ n u) + 1 : ℕ) : ℝ) ≤ ((#(betaA G ℓ n u) : ℕ) : ℝ) := by
        exact_mod_cast hca
      simpa [Nat.cast_add, Nat.cast_one] using hR
    · right
      have hcan : #(betaA G ℓ n u) = n ∧ #(betaC G ℓ n u) = n := by omega
      exact ⟨by exact_mod_cast hcan.1, by exact_mod_cast hcan.2⟩
  have hS_parts : ∑ v : V, (G.degree v : ℝ) =
      ∑ v ∈ insert u (betaC G ℓ n u), (G.degree v : ℝ) +
      ∑ v ∈ betaA G ℓ n u, (G.degree v : ℝ) +
      (∑ v ∈ betaZ1 G ℓ n u, (G.degree v.1 : ℝ) +
        ∑ v ∈ Y0, (G.degree v.1 : ℝ) + ∑ v ∈ Y2, (G.degree v.1 : ℝ)) := by
    have h := sum_degrees_eq_parts G ℓ n u
    rw [hB_eq_B1, hB1_split] at h
    have hR := congrArg (Nat.cast (R := ℝ)) h
    simpa [Nat.cast_sum, Nat.cast_add] using hR
  have hCu : ∑ v ∈ insert u (betaC G ℓ n u), (G.degree v : ℝ) ≤
      ((#(betaC G ℓ n u) : ℝ) + 1) * (2 * (G.maxDegree : ℝ) - (#(betaC G ℓ n u) : ℝ)) / 2 := by
    have h := sum_degree_insert_u_betaC_le hℓ hV hu hfree
    linarith
  have hA : ∑ v ∈ betaA G ℓ n u, (G.degree v : ℝ) ≤
      (#(betaA G ℓ n u) : ℝ) * (2 * (n : ℝ) - (G.maxDegree : ℝ) + 2 * (ℓ : ℝ)) := by
    have hNat : ∑ v ∈ betaA G ℓ n u, G.degree v ≤
        #(betaA G ℓ n u) * (2 * n - G.maxDegree + 2 * ℓ) := by
      calc ∑ v ∈ betaA G ℓ n u, G.degree v
          ≤ ∑ _ ∈ betaA G ℓ n u, (2 * n - G.maxDegree + 2 * ℓ) :=
              Finset.sum_le_sum fun v hv ↦ degree_le_of_mem_betaA hv
        _ = #(betaA G ℓ n u) * (2 * n - G.maxDegree + 2 * ℓ) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hR := Nat.cast_le (α := ℝ) |>.mpr hNat
    have hΔ_le_nat : G.maxDegree ≤ 2 * n := maxDegree_le_two_mul hV
    simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_sub hΔ_le_nat] using hR
  have hlt := case2_sum_algebraic_lt ht_ge ht_pos hℓR hn_eq hΔ_ge hΔ_le haN_ge haN_le
    hy0_le_real hy2_le hca_or hCu hA hsum_Z_real hsum_Y0_real hsum_Y2_real
  linarith

end CaseTwo

section MainBetaLeN

variable {V : Type*} [Fintype V]

/-- **Main Section 4 contradiction (`arXiv:2605.03825`, Section 4)**: if `β ≤ n` under the
hypotheses of Theorem `thm: main 2n+1` (`3 ≤ ℓ`, `thresholdPoly ℓ ≤ n`, `|V| = 2n + 1`,
`e(G) ≥ n^2 + n`, `IsEqualDegreePathFree G (2ℓ + 1)`), then `False`. -/
theorem beta_le_n_false {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ n : ℕ}
    (hℓ : 3 ≤ ℓ) (hn : thresholdPoly ℓ ≤ n) (hV : Fintype.card V = 2 * n + 1)
    (hE : n ^ 2 + n ≤ #G.edgeFinset) (hfree : IsEqualDegreePathFree G (2 * ℓ + 1))
    (hβ : maxDupDegree G ≤ n) : False := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
  have hu' : G.degree u = G.maxDegree := hu.symm
  by_cases ha : #(betaA G ℓ n u) < n
  · exact beta_le_n_case1 hℓ hn hV hE hfree hβ hu' ha
  · exact beta_le_n_case2 hℓ hn hV hE hfree hβ hu' (not_lt.mp ha)

end MainBetaLeN

end Papers.arxiv_2605_03825
