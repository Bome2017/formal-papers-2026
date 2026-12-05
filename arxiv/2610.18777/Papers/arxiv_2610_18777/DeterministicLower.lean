module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.DeterministicLowerBase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Tradeoffs, Round Complexity, Certificates, and Demand-OR Bounds

Formalizes Sections 6.3 and 6.4 of "Bipartite Matching with Few Rounds of Demand Queries"
(`arXiv:2610.18777`, `deterministic.tex`).
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Theorem `thm:deterministic-tradeoff` and Section 6.3 Corollaries -/

/-- **Theorem `thm:deterministic-tradeoff`, part (i)** (`deterministic.tex:32`):
If `k q < n`, no deterministic `k`-round algorithm using at most `q` demand queries per round
that always outputs a valid matching can guarantee any finite multiplicative approximation on
every graph. -/
theorem deterministic_tradeoff_infeasible {n k q : ℕ} (hn : 1 ≤ n) (hkq : k * q < n)
    (alg : DetDemandAlg n (Finset (Fin n × Fin n)) k q)
    (hvalid : ∀ G, IsMatching G (alg.eval G)) :
    ∃ G : BipartiteGraph n, maxMatchingSize G = 1 ∧ (alg.eval G).card = 0 := by
  let queried : Finset (Fin n) := (alg.allQueries (emptyGraph n)).map DemandQuery.u |>.toFinset
  have hqcard : queried.card < n := by
    calc
      queried.card ≤ ((alg.allQueries (emptyGraph n)).map DemandQuery.u).length :=
        List.toFinset_card_le _
      _ = (alg.allQueries (emptyGraph n)).length := List.length_map _
      _ ≤ k * q := alg.length_allQueries_le (emptyGraph n)
      _ < n := hkq
  have hlt : queried.card < (Finset.univ : Finset (Fin n)).card := by simpa using hqcard
  obtain ⟨u, _, hunot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let v₀ : Fin n := ⟨0, hn⟩
  let G := singleEdgeGraph n u v₀
  have hagree : ∀ qr ∈ alg.allQueries (emptyGraph n), dem (emptyGraph n) qr = dem G qr := by
    intro qr hqr
    have hne : qr.u ≠ u := fun heq ↦
      hunot (List.mem_toFinset.mpr (List.mem_map.mpr ⟨qr, hqr, heq⟩))
    have h1 : dem (emptyGraph n) qr = none :=
      dem_eq_none_iff.mpr fun _ ↦ emptyGraph_apply n _
    have h2 : dem G qr = none := dem_eq_none_iff.mpr fun w ↦ by
      simp [G, hne]
    rw [h1, h2]
  have heq : alg.eval (emptyGraph n) = alg.eval G := alg.eval_eq_of_agrees hagree
  have hempty : (alg.eval (emptyGraph n)).card = 0 := by
    have hle := card_le_maxMatchingSize_of_isMatching (hvalid (emptyGraph n))
    rw [maxMatchingSize_emptyGraph] at hle
    omega
  exact ⟨G, maxMatchingSize_singleEdgeGraph u v₀, heq ▸ hempty⟩

/-- **Theorem `thm:deterministic-tradeoff`, part (ii)** (`deterministic.tex:35`):
For `n ≥ 2`, `1 ≤ q ≤ n²`, `k ≥ 1`, `k q ≥ n`, there is a deterministic `k`-round `q`-query
demand-query algorithm achieving approximation factor `O(max(1, n² D² / (k² q)))`. -/
theorem deterministic_tradeoff_upper {n k q : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hq1 : 1 ≤ q)
    (hqn2 : q ≤ n ^ 2) (hkq : n ≤ k * q) :
    ∃ alg : DetDemandAlg n (Finset (Fin n × Fin n)) k q,
      ∀ G : BipartiteGraph n,
        IsMatching G (alg.eval G) ∧
          (maxMatchingSize G : ℝ) ≤
            16384 * max (1 : ℝ) ((n : ℝ) ^ 2 * (depthParam n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) *
              ((alg.eval G).card : ℝ) := by
  obtain ⟨alg, halg⟩ := deterministic_tradeoff_upper_with_cover hn hk hq1 hqn2 hkq
  refine ⟨alg.map Prod.fst, fun G ↦ ?_⟩
  rw [DetDemandAlg.eval_map]
  obtain ⟨hM, _, _, hmu, hC⟩ := halg G
  exact ⟨hM, (Nat.cast_le.mpr hmu).trans hC⟩

private lemma det_lb_term2_bound {n k q : ℕ} {x y : ℝ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hx : x ≤ 512 * ((k : ℝ) ^ 2 * q / n) * lambdaParam n k q) (hy : (n : ℝ) / 3 ≤ y) :
    (1 / 1536 : ℝ) * ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) * x ≤ y := by
  have hlam_pos : 0 < lambdaParam n k q := lambdaParam_pos (by omega)
  have hmul := mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ (1 / 1536 : ℝ) * ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)))
  have hsimp : (1 / 1536 : ℝ) * ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) *
      (512 * ((k : ℝ) ^ 2 * q / n) * lambdaParam n k q) = (n : ℝ) / 3 := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have hl0 : lambdaParam n k q ≠ 0 := hlam_pos.ne'
    field_simp
    ring
  linarith

private lemma det_lb_small_n2_max_le {n k q : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hkq : n ≤ k * q) (hθ : ¬ 1 ≤ n ^ 2 / (64 * k * q)) :
    max (1 : ℝ) ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) ≤ 128 := by
  have hn1 : 1 ≤ n := by omega
  have hlam_pos : 0 < lambdaParam n k q := lambdaParam_pos hn1
  have hlt_n2 : n ^ 2 < 64 * k * q := by
    by_contra hge
    push Not at hge
    have := Nat.div_pos hge (by positivity : 0 < 64 * k * q)
    omega
  have hlam_ge : (1 / 2 : ℝ) ≤ lambdaParam n k q := by
    rw [lambdaParam_eq]
    have hx1 : (1 : ℝ) ≤ (k * q : ℝ) / n := by
      rw [one_le_div (by positivity : (0 : ℝ) < n)]
      exact_mod_cast hkq
    have hexp : Real.exp (1 / 2) ≤ 3 := by
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    have hlog : (1 / 2 : ℝ) ≤ Real.log 3 := by
      rw [← Real.log_exp (1 / 2)]
      exact Real.log_le_log (Real.exp_pos _) hexp
    exact hlog.trans (Real.log_le_log (by norm_num) (by linarith))
  have hfrac_le : (n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q) ≤ 128 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (n : ℝ) ^ 2 ≤ 64 * (k : ℝ) * q := by exact_mod_cast hlt_n2.le
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : (k : ℝ) * q ≤ (k : ℝ) ^ 2 * q := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
    nlinarith
  exact max_le (by norm_num) hfrac_le

/-- **Theorem `thm:deterministic-tradeoff`, part (iii)** (`deterministic.tex:41`):
Every deterministic `k`-round `q`-query demand-query algorithm that always returns a valid
matching has worst-case approximation factor at least
`c * max(1, n² / (k² q Λ))` for an explicit constant `c = 1 / 1536`. -/
theorem deterministic_tradeoff_lower {n k q : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hkq : n ≤ k * q) (alg : DetDemandAlg n (Finset (Fin n × Fin n)) k q)
    (hvalid : ∀ G, IsMatching G (alg.eval G)) :
    ∃ G : BipartiteGraph n, 0 < maxMatchingSize G ∧
      (1 / 1536 : ℝ) * max (1 : ℝ) ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) *
        ((alg.eval G).card : ℝ) ≤ (maxMatchingSize G : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  by_cases hθ : 1 ≤ n ^ 2 / (64 * k * q)
  · obtain ⟨G_small, G_large, heq, hmu_large, T, hTcov, hTcard⟩ :=
      deterministic_completions hn hk hq hkq hθ alg
    refine ⟨G_large, by omega, ?_⟩
    have hcard_le_T : (alg.eval G_large).card ≤ T.card := by
      rw [← heq]
      have h1 := card_le_size_of_matching_vertexCover (hvalid G_small) hTcov
      simpa [VertexCover.size] using h1
    have hmu_ge : (n : ℝ) / 3 ≤ (maxMatchingSize G_large : ℝ) := by
      have h1 : n ≤ 3 * (n / 2) := by omega
      have h2 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((n / 2 : ℕ) : ℝ) ≤ (maxMatchingSize G_large : ℝ) := by exact_mod_cast hmu_large
      linarith
    have hterm1 :
        (1 / 1536 : ℝ) * ((alg.eval G_large).card : ℝ) ≤ (maxMatchingSize G_large : ℝ) := by
      have hle : ((alg.eval G_large).card : ℝ) ≤ (maxMatchingSize G_large : ℝ) := by
        exact_mod_cast card_le_maxMatchingSize_of_isMatching (hvalid G_large)
      linarith [Nat.cast_nonneg (α := ℝ) (alg.eval G_large).card]
    have hterm2 := det_lb_term2_bound hn hk hq ((Nat.cast_le.mpr hcard_le_T).trans hTcard) hmu_ge
    rcases le_total (1 : ℝ) ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) with hle | hge
    · rw [max_eq_right hle]; exact hterm2
    · rw [max_eq_left hge]; simpa using hterm1
  · let G := singleEdgeGraph n ⟨0, hn1⟩ ⟨0, hn1⟩
    refine ⟨G, by rw [maxMatchingSize_singleEdgeGraph]; omega, ?_⟩
    have hcard_le : ((alg.eval G).card : ℝ) ≤ (maxMatchingSize G : ℝ) := by
      exact_mod_cast card_le_maxMatchingSize_of_isMatching (hvalid G)
    have hmax_le := det_lb_small_n2_max_le hn hk hq hkq hθ
    nlinarith [Nat.cast_nonneg (α := ℝ) (alg.eval G).card]

/-- **Corollary `cor:deterministic-round-complexity`, upper bound** (`deterministic.tex:576`):
For `2 ≤ n ≤ q ≤ n²`, there is a deterministic Demand-OR algorithm (hence also a demand-query
algorithm) constructing a maximal matching (hence a 2-approximation) using at most `q` queries
per round and `k ≤ D * (2√2 n / √q + 2)` rounds. -/
theorem deterministic_round_complexity_upper {n q : ℕ} (hn : 2 ≤ n) (hnq : n ≤ q) :
    ∃ (k : ℕ) (alg : DetDemandORAlg n (Finset (Fin n × Fin n)) k q),
      (k : ℝ) ≤ (depthParam n : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt q + 2) ∧
      ∀ G : BipartiteGraph n,
        IsMaximalMatching G (alg.eval G) ∧ maxMatchingSize G ≤ 2 * (alg.eval G).card := by
  have hgq : 2 * 1 ≤ q := by omega
  obtain ⟨k, alg, hk, halg⟩ := deterministic_groups (n := n) (g := 1) (q := q) le_rfl (by omega) hgq
  refine ⟨k, alg.map Prod.fst, by simpa using hk, fun G ↦ ?_⟩
  rw [DetDemandORAlg.eval_map]
  obtain ⟨_, _, _, hmu, hmax⟩ := halg G
  exact ⟨hmax rfl, by simpa using hmu⟩

/-- **Corollary `cor:deterministic-round-complexity`, lower bound** (`deterministic.tex:576`):
Any deterministic `k`-round `q`-query demand-query algorithm (for `2 ≤ n ≤ q ≤ n²`) that
achieves a fixed `α`-approximation (`α ≥ 1`) on every bipartite graph requires
`k ≥ n / √(1536 α q log(2 + n²))` rounds (and if `k > n` then `k ≥ n / √(q log n)` trivially). -/
theorem deterministic_round_complexity_lower {n k q : ℕ} {α : ℝ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hnq : n ≤ q) (hqn2 : q ≤ n ^ 2) (hα : 1 ≤ α)
    (alg : DetDemandAlg n (Finset (Fin n × Fin n)) k q)
    (hvalid : ∀ G, IsMatching G (alg.eval G))
    (happrox : ∀ G, (maxMatchingSize G : ℝ) ≤ α * ((alg.eval G).card : ℝ)) :
    (n : ℝ) / Real.sqrt (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2)) ≤ (k : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  by_cases hkn : n < k
  · have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hlog1 : (1 : ℝ) ≤ Real.log (2 + (n : ℝ) ^ 2) := by
        have h6 : (6 : ℝ) ≤ 2 + (n : ℝ) ^ 2 := by
          have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        have he6 : Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
        calc
          (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (2 + (n : ℝ) ^ 2) := Real.log_le_log (Real.exp_pos 1) (he6.trans h6)
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
      have h1 : (1 : ℝ) ≤ 1536 * α * (q : ℝ) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hlog1 (by positivity : (0 : ℝ) ≤ 1536 * α * (q : ℝ))]
    calc
      (n : ℝ) / Real.sqrt (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2))
          ≤ (n : ℝ) / 1 := div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) hsqrt_ge
      _ = (n : ℝ) := div_one _
      _ ≤ (k : ℝ) := by exact_mod_cast hkn.le
  · push Not at hkn
    have hkq : n ≤ k * q := hnq.trans (Nat.le_mul_of_pos_left q hk)
    obtain ⟨G, hmu_pos, hlb⟩ := deterministic_tradeoff_lower hn hk (by omega) hkq alg hvalid
    have happ := happrox G
    have hlam_le : lambdaParam n k q ≤ Real.log (2 + (n : ℝ) ^ 2) := by
      rw [lambdaParam_eq]
      apply Real.log_le_log (by positivity)
      have h1 : (k : ℝ) * q / n ≤ (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
        have hkn_r : (k : ℝ) ≤ n := by exact_mod_cast hkn
        have hqn2_r : (q : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hqn2
        nlinarith [Nat.cast_nonneg (α := ℝ) q]
      linarith
    have hlam_pos : 0 < lambdaParam n k q := lambdaParam_pos (by omega)
    have hcard_pos : (0 : ℝ) < ((alg.eval G).card : ℝ) := by
      have hmu_r : (0 : ℝ) < maxMatchingSize G := by exact_mod_cast hmu_pos
      by_contra hle
      push Not at hle
      have h0 : ((alg.eval G).card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, mul_zero] at happ
      linarith
    have hbound : (n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q) ≤ 1536 * α := by
      have hmax : (n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q) ≤
          max (1 : ℝ) ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) := le_max_right _ _
      have h1 : (1 / 1536 : ℝ) * ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) *
          ((alg.eval G).card : ℝ) ≤ α * ((alg.eval G).card : ℝ) := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 1 / 1536)) hcard_pos.le
        linarith
      have h2 := le_of_mul_le_mul_right h1 hcard_pos
      linarith
    have hn2_le : (n : ℝ) ^ 2 ≤
        (k : ℝ) ^ 2 * (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2)) := by
      have h1 : (n : ℝ) ^ 2 ≤ 1536 * α * ((k : ℝ) ^ 2 * q * lambdaParam n k q) :=
        (div_le_iff₀ (by positivity)).mp hbound
      have h2 : (k : ℝ) ^ 2 * q * lambdaParam n k q ≤
          (k : ℝ) ^ 2 * q * Real.log (2 + (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hlam_le (by positivity)
      nlinarith
    have hlog_pos : 0 < Real.log (2 + (n : ℝ) ^ 2) := lt_of_lt_of_le hlam_pos hlam_le
    rw [div_le_iff₀ (by positivity)]
    have hsq : (n : ℝ) ^ 2 ≤
        ((k : ℝ) * Real.sqrt (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hn2_le
    nlinarith [Nat.cast_nonneg (α := ℝ) n,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
        (Real.sqrt_nonneg (1536 * α * (q : ℝ) * Real.log (2 + (n : ℝ) ^ 2)))]

/-- **Corollary `cor:deterministic-certificates`, lower bound for fractional matching**
(`deterministic.tex:615`):
Every deterministic `k`-round `q`-query algorithm returning a valid fractional matching on every
graph suffers the same `Ω(max(1, n² / (k² q Λ)))` worst-case approximation lower bound. -/
theorem deterministic_certificates_lower_fractional {n k q : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hkq : n ≤ k * q) (alg : DetDemandAlg n (Fin n × Fin n → ℝ) k q)
    (hvalid : ∀ G, IsFractionalMatching G (alg.eval G)) :
    ∃ G : BipartiteGraph n, 0 < maxMatchingSize G ∧
      (1 / 1536 : ℝ) * max (1 : ℝ) ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) *
        fractionalMatchingValue (alg.eval G) ≤ (maxMatchingSize G : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  by_cases hθ : 1 ≤ n ^ 2 / (64 * k * q)
  · obtain ⟨G_small, G_large, heq, hmu_large, T, hTcov, hTcard⟩ :=
      deterministic_completions hn hk hq hkq hθ alg
    refine ⟨G_large, by omega, ?_⟩
    have hval_le_T : fractionalMatchingValue (alg.eval G_large) ≤ (T.card : ℝ) := by
      rw [← heq]
      have h1 := fractionalMatchingValue_le_vertexCover_size (hvalid G_small) hTcov
      simpa [VertexCover.size] using h1
    have hval_nn : 0 ≤ fractionalMatchingValue (alg.eval G_large) := by
      rw [fractionalMatchingValue_eq_sum]
      exact Finset.sum_nonneg fun e _ ↦ (isFractionalMatching_iff.mp (hvalid G_large)).1 e
    have hmu_ge : (n : ℝ) / 3 ≤ (maxMatchingSize G_large : ℝ) := by
      have h1 : n ≤ 3 * (n / 2) := by omega
      have h2 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((n / 2 : ℕ) : ℝ) ≤ (maxMatchingSize G_large : ℝ) := by exact_mod_cast hmu_large
      linarith
    have hterm1 : (1 / 1536 : ℝ) * fractionalMatchingValue (alg.eval G_large) ≤
        (maxMatchingSize G_large : ℝ) := by
      have hle := fractionalMatchingValue_le_maxMatchingSize (hvalid G_large)
      linarith
    have hterm2 := det_lb_term2_bound hn hk hq (hval_le_T.trans hTcard) hmu_ge
    rcases le_total (1 : ℝ) ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) with hle | hge
    · rw [max_eq_right hle]; exact hterm2
    · rw [max_eq_left hge]; simpa using hterm1
  · let G := singleEdgeGraph n ⟨0, hn1⟩ ⟨0, hn1⟩
    refine ⟨G, by rw [maxMatchingSize_singleEdgeGraph]; omega, ?_⟩
    have hval_le := fractionalMatchingValue_le_maxMatchingSize (hvalid G)
    have hval_nn : 0 ≤ fractionalMatchingValue (alg.eval G) := by
      rw [fractionalMatchingValue_eq_sum]
      exact Finset.sum_nonneg fun e _ ↦ (isFractionalMatching_iff.mp (hvalid G)).1 e
    have hmax_le := det_lb_small_n2_max_le hn hk hq hkq hθ
    nlinarith

/-- **Corollary `cor:deterministic-certificates`, lower bound for minimum vertex cover**
(`deterministic.tex:615`):
Every deterministic `k`-round `q`-query algorithm returning a valid vertex cover on every graph
suffers the same `Ω(max(1, n² / (k² q Λ)))` worst-case approximation lower bound. -/
theorem deterministic_certificates_lower_vertexCover {n k q : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hkq : n ≤ k * q) (alg : DetDemandAlg n (VertexCover (Fin n) (Fin n)) k q)
    (hvalid : ∀ G, IsVertexCover G (alg.eval G)) :
    ∃ G : BipartiteGraph n,
      (1 / 1536 : ℝ) * max (1 : ℝ) ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) *
        (minVertexCoverSize G : ℝ) ≤ ((alg.eval G).size : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  by_cases hθ : 1 ≤ n ^ 2 / (64 * k * q)
  · obtain ⟨G_small, G_large, heq, hmu_large, T, hTcov, hTcard⟩ :=
      deterministic_completions hn hk hq hkq hθ alg
    refine ⟨G_small, ?_⟩
    have hC_ge : n / 2 ≤ (alg.eval G_small).size := by
      rw [heq]
      have h1 := minVertexCoverSize_le_of_isVertexCover (hvalid G_large)
      rw [← maxMatchingSize_eq_minVertexCoverSize] at h1
      exact hmu_large.trans h1
    have htau_le_T : minVertexCoverSize G_small ≤ T.card := by
      simpa [VertexCover.size] using minVertexCoverSize_le_of_isVertexCover hTcov
    have hC_ge_r : (n : ℝ) / 3 ≤ ((alg.eval G_small).size : ℝ) := by
      have h1 : n ≤ 3 * (n / 2) := by omega
      have h2 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((n / 2 : ℕ) : ℝ) ≤ ((alg.eval G_small).size : ℝ) := by exact_mod_cast hC_ge
      linarith
    have hterm1 : (1 / 1536 : ℝ) * (minVertexCoverSize G_small : ℝ) ≤
        ((alg.eval G_small).size : ℝ) := by
      have hle : (minVertexCoverSize G_small : ℝ) ≤ ((alg.eval G_small).size : ℝ) := by
        exact_mod_cast minVertexCoverSize_le_of_isVertexCover (hvalid G_small)
      linarith [Nat.cast_nonneg (α := ℝ) (minVertexCoverSize G_small)]
    have hterm2 := det_lb_term2_bound hn hk hq ((Nat.cast_le.mpr htau_le_T).trans hTcard) hC_ge_r
    rcases le_total (1 : ℝ) ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) with hle | hge
    · rw [max_eq_right hle]; exact hterm2
    · rw [max_eq_left hge]; simpa using hterm1
  · let G := singleEdgeGraph n ⟨0, hn1⟩ ⟨0, hn1⟩
    refine ⟨G, ?_⟩
    have htau_le : (minVertexCoverSize G : ℝ) ≤ ((alg.eval G).size : ℝ) := by
      exact_mod_cast minVertexCoverSize_le_of_isVertexCover (hvalid G)
    have hmax_le := det_lb_small_n2_max_le hn hk hq hkq hθ
    nlinarith [Nat.cast_nonneg (α := ℝ) (minVertexCoverSize G)]

private lemma depthParam_sq_le_rpow {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn4 : 4 ≤ n)
    (hpow_C : (65536 : ℝ) * (8 / ε + 2) ^ 2 ≤ (n : ℝ) ^ (ε / 2)) :
    Real.log (n : ℝ) ≤ (4 / ε) * (n : ℝ) ^ (ε / 4) ∧
      16384 * (depthParam n : ℝ) ^ 2 ≤ (n : ℝ) ^ ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog_bound : Real.log (n : ℝ) ≤ (4 / ε) * (n : ℝ) ^ (ε / 4) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (ε / 4))
    rw [Real.log_rpow hn_pos] at h1
    have h2 : (ε / 4) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / 4) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 / ε)
    have hsimp : (4 / ε) * ((ε / 4) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by field_simp
    linarith
  have hD_bound : (depthParam n : ℝ) ≤ (8 / ε + 2) * (n : ℝ) ^ (ε / 4) := by
    have hD1 : (depthParam n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 2 := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hDle : depthParam n ≤ Nat.log 2 n + 2 := by
        have hclog : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
          (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr
            (Nat.lt_pow_succ_log_self (by omega : 1 < 2) n).le
        have hDef : depthParam n = 1 + Nat.clog 2 n := depthParam_eq n
        omega
      have hnat : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow] at this
      have hD_r : (depthParam n : ℝ) ≤ (Nat.log 2 n : ℝ) + 2 := by exact_mod_cast hDle
      linarith
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (1 / 2) ≤ 2 := by
        have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2)]
      rw [← Real.log_exp (1 / 2)]
      exact Real.log_le_log (Real.exp_pos _) hexp
    have hdiv : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.log_nonneg hn1]
    have hn_rpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 4) := Real.one_le_rpow hn1 (by positivity)
    have hdist : (8 / ε + 2) * (n : ℝ) ^ (ε / 4) =
        2 * ((4 / ε) * (n : ℝ) ^ (ε / 4)) + 2 * (n : ℝ) ^ (ε / 4) := by ring
    linarith
  have hD2_le : 16384 * (depthParam n : ℝ) ^ 2 ≤ (n : ℝ) ^ ε := by
    have h1 : (depthParam n : ℝ) ^ 2 ≤ ((8 / ε + 2) * (n : ℝ) ^ (ε / 4)) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (depthParam n)]
    have h2 : ((8 / ε + 2) * (n : ℝ) ^ (ε / 4)) ^ 2 =
        (8 / ε + 2) ^ 2 * (n : ℝ) ^ (ε / 2) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (ε / 4)) 2, ← Real.rpow_mul hn_pos.le]
      ring_nf
    have h3 : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hn_pos]; ring_nf
    nlinarith [Real.rpow_nonneg hn_pos.le (ε / 2)]
  exact ⟨hlog_bound, hD2_le⟩

private lemma deterministic_exponents_lower_factor {γ δ ε : ℝ} (hγ : 0 ≤ γ) (hδ1 : -1 ≤ δ)
    (hε : 0 < ε) {n k q : ℕ} (hn4 : 4 ≤ n) (hk1 : 1 ≤ k) (hq1 : 1 ≤ q) (hq_le_n2 : q ≤ n ^ 2)
    (hk_def : k = ⌈(n : ℝ) ^ γ⌉₊) (hq_def : q = min (n ^ 2) ⌈(n : ℝ) ^ (1 + δ)⌉₊)
    (hpow_C : (65536 : ℝ) * (8 / ε + 2) ^ 2 ≤ (n : ℝ) ^ (ε / 2))
    (hlog_bound : Real.log (n : ℝ) ≤ (4 / ε) * (n : ℝ) ^ (ε / 4)) :
    (n : ℝ) ^ (max (0 : ℝ) (1 - δ - 2 * γ) - ε) ≤
      (1 / 1536 : ℝ) * max (1 : ℝ) ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_eps2_ge : (65536 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by
    have h1 : (1 : ℝ) ≤ (8 / ε + 2) ^ 2 := by
      have : (0 : ℝ) ≤ 8 / ε := by positivity
      nlinarith
    nlinarith
  have hn_eps_ge : (n : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  by_cases hneg : 1 - δ - 2 * γ ≤ 0
  · rw [max_eq_left hneg, zero_sub, Real.rpow_neg hn_pos.le]
    have h1 : ((n : ℝ) ^ ε)⁻¹ ≤ (1 / 1536 : ℝ) := by
      rw [inv_eq_one_div, one_div_le_one_div (Real.rpow_pos_of_pos hn_pos ε) (by norm_num)]
      linarith
    exact h1.trans (by
      have := le_max_left (1 : ℝ) ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q))
      nlinarith)
  · push Not at hneg
    rw [max_eq_right hneg.le]
    have hγ1 : γ ≤ 1 := by linarith
    have hk_le : (k : ℝ) ≤ 2 * (n : ℝ) ^ γ := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ γ := Real.one_le_rpow hn1 hγ
      rw [hk_def]
      linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hn_pos.le γ)]
    have hq_le : (q : ℝ) ≤ 2 * (n : ℝ) ^ (1 + δ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 + δ) := Real.one_le_rpow hn1 (by linarith)
      have h2 : (q : ℝ) ≤ (⌈(n : ℝ) ^ (1 + δ)⌉₊ : ℝ) := by
        rw [hq_def]; exact_mod_cast min_le_right _ _
      linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hn_pos.le (1 + δ))]
    have hlam_le : lambdaParam n k q ≤ (16 / ε) * (n : ℝ) ^ (ε / 4) := by
      rw [lambdaParam_eq]
      have hkn : (k : ℝ) ≤ 2 * (n : ℝ) := by
        have : (n : ℝ) ^ γ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hγ1
        rw [Real.rpow_one] at this; linarith
      have hqn2 : (q : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hq_le_n2
      have harg : 2 + (k : ℝ) * q / n ≤ (n : ℝ) ^ 4 := by
        have hkq_div : (k : ℝ) * q / n ≤ 2 * (n : ℝ) ^ 2 := by
          rw [div_le_iff₀ hn_pos]
          exact (mul_le_mul hkn hqn2 (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
        have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        have h2le : (2 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
        have h4le : 4 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
          have h1 : 4 ≤ (n : ℝ) ^ 2 := by nlinarith
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (n : ℝ))
          linarith [show (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = (n : ℝ) ^ 4 by ring]
        linarith
      have hlog4 : Real.log (2 + (k : ℝ) * q / n) ≤ 4 * Real.log (n : ℝ) := by
        have h1 := Real.log_le_log (by positivity) harg
        rwa [Real.log_pow] at h1
      have h4eq : (16 / ε) * (n : ℝ) ^ (ε / 4) = 4 * ((4 / ε) * (n : ℝ) ^ (ε / 4)) := by ring
      linarith
    have hlam_pos : 0 < lambdaParam n k q := lambdaParam_pos (by omega)
    have hprod_den : 1536 * ((k : ℝ) ^ 2 * q * lambdaParam n k q) ≤
        (n : ℝ) ^ (2 * γ + 1 + δ + ε) := by
      have hk2 : (k : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (2 * γ) := by
        have heq : ((n : ℝ) ^ γ) ^ 2 = (n : ℝ) ^ (2 * γ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ γ) 2, ← Real.rpow_mul hn_pos.le]; ring_nf
        have h1 := mul_le_mul hk_le hk_le (Nat.cast_nonneg _) (by positivity)
        have h2 : (2 * (n : ℝ) ^ γ) * (2 * (n : ℝ) ^ γ) = 4 * ((n : ℝ) ^ γ) ^ 2 := by ring
        have h3 : (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 := by ring
        linarith
      have hkq_ub : (k : ℝ) ^ 2 * q ≤ 8 * (n : ℝ) ^ (2 * γ + 1 + δ) := by
        have heq : (n : ℝ) ^ (2 * γ) * (n : ℝ) ^ (1 + δ) = (n : ℝ) ^ (2 * γ + 1 + δ) := by
          rw [← Real.rpow_add hn_pos]; ring_nf
        have h1 := mul_le_mul hk2 hq_le (Nat.cast_nonneg _) (by positivity)
        linarith
      have hconst : 1536 * 8 * (16 / ε) * (n : ℝ) ^ (ε / 4) ≤ (n : ℝ) ^ ε := by
        have h1 : 1536 * 8 * (16 / ε) ≤ 65536 * (8 / ε + 2) ^ 2 := by
          have h8e : (0 : ℝ) ≤ 8 / ε := by positivity
          have hsq : 4 * (8 / ε) ≤ (8 / ε + 2) ^ 2 := by nlinarith
          have h16 : 16 / ε = 2 * (8 / ε) := by ring
          linarith
        have h2 : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 4) ≤ (n : ℝ) ^ ε := by
          rw [← Real.rpow_add hn_pos]
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        have h3 : 1536 * 8 * (16 / ε) * (n : ℝ) ^ (ε / 4) ≤
            (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 4) :=
          mul_le_mul_of_nonneg_right (h1.trans hpow_C) (by positivity)
        exact h3.trans h2
      have hmul := mul_le_mul hkq_ub hlam_le hlam_pos.le (by positivity)
      have hmul2 : 1536 * ((k : ℝ) ^ 2 * q * lambdaParam n k q) ≤
          (1536 * 8 * (16 / ε) * (n : ℝ) ^ (ε / 4)) * (n : ℝ) ^ (2 * γ + 1 + δ) := by
        linarith
      calc
        1536 * ((k : ℝ) ^ 2 * q * lambdaParam n k q)
            ≤ (1536 * 8 * (16 / ε) * (n : ℝ) ^ (ε / 4)) * (n : ℝ) ^ (2 * γ + 1 + δ) := hmul2
        _ ≤ (n : ℝ) ^ ε * (n : ℝ) ^ (2 * γ + 1 + δ) :=
            mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = (n : ℝ) ^ (2 * γ + 1 + δ + ε) := by rw [← Real.rpow_add hn_pos, add_comm]
    have hfrac : (n : ℝ) ^ (1 - δ - 2 * γ - ε) ≤
        (1 / 1536 : ℝ) * ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have heq_rhs : (1 / 1536 : ℝ) * ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) =
          (n : ℝ) ^ 2 / (1536 * ((k : ℝ) ^ 2 * q * lambdaParam n k q)) := by ring
      rw [heq_rhs, le_div_iff₀ (by positivity)]
      calc
        (n : ℝ) ^ (1 - δ - 2 * γ - ε) * (1536 * ((k : ℝ) ^ 2 * q * lambdaParam n k q))
            ≤ (n : ℝ) ^ (1 - δ - 2 * γ - ε) * (n : ℝ) ^ (2 * γ + 1 + δ + ε) :=
              mul_le_mul_of_nonneg_left hprod_den (by positivity)
        _ = (n : ℝ) ^ 2 := by
              rw [← Real.rpow_add hn_pos]
              have hexp : 1 - δ - 2 * γ - ε + (2 * γ + 1 + δ + ε) = (2 : ℝ) := by ring
              rw [hexp, Real.rpow_two]
    exact hfrac.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))

/-- **Corollary `cor:deterministic-exponents`** (`deterministic.tex:599`):
For fixed exponents `γ ≥ 0`, `-1 ≤ δ ≤ 1` with `γ + δ ≥ 0`, setting `k = ⌈n^γ⌉₊` and
`q = min (n²) ⌈n^{1+δ}⌉₊`, for every `ε > 0` there is `N` such that for all `n ≥ N`:
(i) there exists a deterministic `k`-round `q`-query algorithm achieving approximation factor at
most `n^{max(0, 1 - δ - 2γ) + ε}`, and
(ii) every always-valid deterministic `k`-round `q`-query algorithm suffers worst-case
approximation factor at least `n^{max(0, 1 - δ - 2γ) - ε}`. -/
theorem deterministic_exponents {γ δ ε : ℝ} (hγ : 0 ≤ γ) (hδ1 : -1 ≤ δ) (hδ2 : δ ≤ 1)
    (hfeas : 0 ≤ γ + δ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let k : ℕ := ⌈(n : ℝ) ^ γ⌉₊
      let q : ℕ := min (n ^ 2) ⌈(n : ℝ) ^ (1 + δ)⌉₊
      (∃ alg : DetDemandAlg n (Finset (Fin n × Fin n)) k q,
        ∀ G : BipartiteGraph n,
          IsMatching G (alg.eval G) ∧
            (maxMatchingSize G : ℝ) ≤
              (n : ℝ) ^ (max (0 : ℝ) (1 - δ - 2 * γ) + ε) * ((alg.eval G).card : ℝ)) ∧
      (∀ alg : DetDemandAlg n (Finset (Fin n × Fin n)) k q,
        (∀ G, IsMatching G (alg.eval G)) →
        ∃ G : BipartiteGraph n, 0 < maxMatchingSize G ∧
          (n : ℝ) ^ (max (0 : ℝ) (1 - δ - 2 * γ) - ε) * ((alg.eval G).card : ℝ) ≤
            (maxMatchingSize G : ℝ)) := by
  have hC_pos : 0 < (65536 : ℝ) * (8 / ε + 2) ^ 2 := by positivity
  let B : ℝ := max 4 (((65536 : ℝ) * (8 / ε + 2) ^ 2) ^ (2 / ε))
  refine ⟨max 4 ⌈B⌉₊, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hB_le : B ≤ (n : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hpow_C : (65536 : ℝ) * (8 / ε + 2) ^ 2 ≤ (n : ℝ) ^ (ε / 2) := by
    have h1 : (((65536 : ℝ) * (8 / ε + 2) ^ 2) ^ (2 / ε)) ≤ (n : ℝ) :=
      (le_max_right _ _).trans hB_le
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ ε / 2)
    rw [← Real.rpow_mul hC_pos.le] at h2
    have hmul : (2 / ε) * (ε / 2) = 1 := by field_simp
    rw [hmul, Real.rpow_one] at h2
    exact h2
  obtain ⟨hlog_bound, hD2_le⟩ := depthParam_sq_le_rpow hε hn4 hpow_C
  set k : ℕ := ⌈(n : ℝ) ^ γ⌉₊
  set q : ℕ := min (n ^ 2) ⌈(n : ℝ) ^ (1 + δ)⌉₊
  have hk_ge : (n : ℝ) ^ γ ≤ (k : ℝ) := Nat.le_ceil _
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
    intro hk0; have h0 : (k : ℝ) = 0 := by exact_mod_cast hk0
    linarith [Real.rpow_pos_of_pos hn_pos γ])
  have hq_le_n2 : q ≤ n ^ 2 := min_le_left _ _
  have hq_ge : (n : ℝ) ^ (1 + δ) ≤ (q : ℝ) := by
    have hle : (n : ℝ) ^ (1 + δ) ≤ (n : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hle2 : (n : ℝ) ^ (1 + δ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
      simpa [Real.rpow_two] using hle
    have hle_ceil : (n : ℝ) ^ (1 + δ) ≤ (⌈(n : ℝ) ^ (1 + δ)⌉₊ : ℝ) := Nat.le_ceil _
    have hq_cast : (q : ℝ) = min ((n ^ 2 : ℕ) : ℝ) (⌈(n : ℝ) ^ (1 + δ)⌉₊ : ℝ) := by
      dsimp only [q]; exact_mod_cast Nat.cast_min (n ^ 2) ⌈(n : ℝ) ^ (1 + δ)⌉₊
    rw [hq_cast]
    exact le_min hle2 hle_ceil
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by
    intro hq0; have h0 : (q : ℝ) = 0 := by exact_mod_cast hq0
    linarith [Real.rpow_pos_of_pos hn_pos (1 + δ)])
  have hkq : n ≤ k * q := by
    have h1 : (n : ℝ) ≤ (k : ℝ) * (q : ℝ) := by
      have hprod : (n : ℝ) ^ (1 + γ + δ) ≤ (k : ℝ) * (q : ℝ) := by
        have heq : (n : ℝ) ^ (1 + γ + δ) = (n : ℝ) ^ γ * (n : ℝ) ^ (1 + δ) := by
          rw [← Real.rpow_add hn_pos]; ring_nf
        rw [heq]
        exact mul_le_mul hk_ge hq_ge (by positivity) (Nat.cast_nonneg _)
      have hnle : (n : ℝ) ≤ (n : ℝ) ^ (1 + γ + δ) := by
        conv_lhs => rw [← Real.rpow_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      exact hnle.trans hprod
    exact_mod_cast h1
  constructor
  · -- Upper bound from `deterministic_tradeoff_upper`.
    obtain ⟨alg, halg⟩ := deterministic_tradeoff_upper hn2 hk1 hq1 hq_le_n2 hkq
    refine ⟨alg, fun G ↦ ?_⟩
    obtain ⟨hM, hmu⟩ := halg G
    refine ⟨hM, hmu.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
    have hrat : (n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q) ≤ (n : ℝ) ^ (1 - δ - 2 * γ) := by
      have hden : (n : ℝ) ^ (2 * γ + 1 + δ) ≤ (k : ℝ) ^ 2 * q := by
        have hk2 : (n : ℝ) ^ (2 * γ) ≤ (k : ℝ) ^ 2 := by
          have : (n : ℝ) ^ (2 * γ) = ((n : ℝ) ^ γ) ^ 2 := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ γ) 2, ← Real.rpow_mul hn_pos.le]; ring_nf
          rw [this]; nlinarith [Real.rpow_nonneg hn_pos.le γ]
        have heq : (n : ℝ) ^ (2 * γ + 1 + δ) = (n : ℝ) ^ (2 * γ) * (n : ℝ) ^ (1 + δ) := by
          rw [← Real.rpow_add hn_pos]; ring_nf
        rw [heq]
        exact mul_le_mul hk2 hq_ge (by positivity) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      calc
        (n : ℝ) ^ 2 = (n : ℝ) ^ (1 - δ - 2 * γ) * (n : ℝ) ^ (2 * γ + 1 + δ) := by
          rw [← Real.rpow_add hn_pos]
          have hexp : 1 - δ - 2 * γ + (2 * γ + 1 + δ) = (2 : ℝ) := by ring
          rw [hexp, Real.rpow_two]
        _ ≤ (n : ℝ) ^ (1 - δ - 2 * γ) * ((k : ℝ) ^ 2 * q) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
    have hmax_le : max (1 : ℝ) ((n : ℝ) ^ 2 * (depthParam n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) ≤
        (depthParam n : ℝ) ^ 2 * (n : ℝ) ^ max (0 : ℝ) (1 - δ - 2 * γ) := by
      have hDge1 : (1 : ℝ) ≤ (depthParam n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ depthParam n := by exact_mod_cast depthParam_pos n
        nlinarith
      refine max_le ?_ ?_
      · have : (1 : ℝ) ≤ (n : ℝ) ^ max (0 : ℝ) (1 - δ - 2 * γ) :=
          Real.one_le_rpow hn1 (le_max_left _ _)
        nlinarith
      · have hsplit : (n : ℝ) ^ 2 * (depthParam n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q) =
            (depthParam n : ℝ) ^ 2 * ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) := by ring
        rw [hsplit]
        refine mul_le_mul_of_nonneg_left (hrat.trans ?_) (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hn1 (le_max_right _ _)
    calc
      16384 * max (1 : ℝ) ((n : ℝ) ^ 2 * (depthParam n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q))
          ≤ 16384 * ((depthParam n : ℝ) ^ 2 * (n : ℝ) ^ max (0 : ℝ) (1 - δ - 2 * γ)) :=
            mul_le_mul_of_nonneg_left hmax_le (by norm_num)
      _ = (16384 * (depthParam n : ℝ) ^ 2) * (n : ℝ) ^ max (0 : ℝ) (1 - δ - 2 * γ) := by ring
      _ ≤ (n : ℝ) ^ ε * (n : ℝ) ^ max (0 : ℝ) (1 - δ - 2 * γ) :=
            mul_le_mul_of_nonneg_right hD2_le (by positivity)
      _ = (n : ℝ) ^ (max (0 : ℝ) (1 - δ - 2 * γ) + ε) := by
            rw [← Real.rpow_add hn_pos, add_comm]
  · -- Lower bound from `deterministic_tradeoff_lower`.
    intro alg hvalid
    obtain ⟨G, hpos, hlb⟩ := deterministic_tradeoff_lower hn2 hk1 hq1 hkq alg hvalid
    exact ⟨G, hpos, le_trans (mul_le_mul_of_nonneg_right
      (deterministic_exponents_lower_factor hγ hδ1 hε hn4 hk1 hq1 hq_le_n2 rfl rfl hpow_C
        hlog_bound) (Nat.cast_nonneg _)) hlb⟩

end Papers.arxiv_2610_18777
