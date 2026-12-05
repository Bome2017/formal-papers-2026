module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yamaan Attwa, Matías Azócar Carvajal,
   Simona Boyadzhiyska, Théo Pierron, Anusch Taraz, "The density of graphs with no $\ell$-path
   connecting equal-degree vertices: a short proof", arXiv:2605.09798,
   https://arxiv.org/abs/2605.09798. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2605_09798.Defs
public import Papers.arxiv_2605_09798.EvenPaths
public import Papers.arxiv_2605_09798.LargeVerticesPaths
public import Papers.arxiv_2605_09798.OddPaths

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Asymptotic Density Theorem and Tightness for Equal-Degree Path Avoidance

Combines the even-length upper bound (`EvenPaths.lean`) and odd-length upper bound (`OddPaths.lean`)
with the complete bipartite and half-graph constructions (`Defs.lean`) to establish Theorem 1.4
(`thm:asymptotic`: $p_\ell(n) \le (\frac{1}{4} + o(1)) n^2$ for all $\ell \ge 6$), asymptotic
tightness $p_\ell(n) / n^2 \to \frac{1}{4}$ for odd $\ell \ge 7$, and concrete intended-domain
non-vacuity checks.

## Main declarations

* `Papers.arxiv_2605_09798.extremalEqualDegreePathEdges_le_subquadratic`: explicit non-asymptotic
  bound `4 * p_ℓ(n) ≤ n ^ 2 + 2 * (3 * Nat.sqrt n + 2 * ℓ + 10) * n` for all `ℓ ≥ 6` and `n`.
* `Papers.arxiv_2605_09798.theorem_asymptotic`: Theorem 1.4 (`thm:asymptotic`), proving that for
  every `ℓ ≥ 6` and every `ε > 0`, `p_ℓ(n) ≤ (1 / 4 + ε) * n ^ 2` for all sufficiently large `n`.
* `Papers.arxiv_2605_09798.odd_asymptotic_lower_bound` and
  `Papers.arxiv_2605_09798.tendsto_extremalEqualDegreePathEdges_div_sq_odd`: asymptotic tightness
  $p_\ell(n) = (\frac{1}{4} + o(1)) n^2$ and $\lim_{n \to \infty} p_\ell(n) / n^2 = \frac{1}{4}$
  for every odd `ℓ ≥ 7`.
* `Papers.arxiv_2605_09798.nonvacuity_intended_domain`: concrete non-degenerate witnesses
  confirming joint satisfiability of the hypotheses in `Defs`, `LargeVerticesPaths`, `EvenPaths`,
  and `OddPaths`.

## Source correspondence

* `thm:asymptotic`: `extremalEqualDegreePathEdges_le_subquadratic`, `theorem_asymptotic`
* Section 1 (`main.tex` line 182, odd-length asymptotic tightness): `odd_asymptotic_lower_bound`,
  `tendsto_extremalEqualDegreePathEdges_div_sq_odd`
-/

@[expose] public section

open Filter SimpleGraph

namespace Papers.arxiv_2605_09798

section AsymptoticUpperBound

/-- Explicit subquadratic upper bound for all `ℓ ≥ 6` and all `n : ℕ`:
`4 * p_ℓ(n) ≤ n ^ 2 + 2 * (3 * Nat.sqrt n + 2 * ℓ + 10) * n`. -/
theorem extremalEqualDegreePathEdges_le_subquadratic {ℓ : ℕ} (hℓ : 6 ≤ ℓ) (n : ℕ) :
    4 * extremalEqualDegreePathEdges ℓ n ≤
      n ^ 2 + 2 * (3 * Nat.sqrt n + 2 * ℓ + 10) * n := by
  rcases Nat.even_or_odd ℓ with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk_eq : ℓ = 2 * k := by omega
    have hk_ge : 3 ≤ k := by omega
    rw [hk_eq]
    have heven := extremalEqualDegreePathEdges_even_le hk_ge n
    have hcoeff : 4 * k + 4 ≤ 2 * (3 * Nat.sqrt n + 2 * (2 * k) + 10) := by omega
    exact heven.trans (Nat.add_le_add_left (Nat.mul_le_mul_right n hcoeff) _)
  · have hk_eq : ℓ = 2 * k + 1 := hk
    have hk_ge : 3 ≤ k := by omega
    rw [hk_eq]
    have hodd := extremalEqualDegreePathEdges_odd_le hk_ge n
    have hcoeff : 3 * Nat.sqrt n + 3 * k + 10 ≤ 3 * Nat.sqrt n + 2 * (2 * k + 1) + 10 := by
      omega
    exact hodd.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hcoeff)) _)

/-- **Theorem 1.4 (`thm:asymptotic`)**: For every `ℓ ≥ 6` and every sufficiently large `n`,
`p_ℓ(n) ≤ (1 / 4 + o(1)) * n ^ 2`. -/
theorem theorem_asymptotic {ℓ : ℕ} (hℓ : 6 ≤ ℓ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (extremalEqualDegreePathEdges ℓ n : ℝ) ≤ (1 / 4 + ε) * (n : ℝ) ^ 2 := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  set C := 3 + 2 * ℓ + 10
  set R := 8 * (K + 1) * C
  refine ⟨R ^ 2 + 1, fun n hn ↦ ?_⟩
  set s := Nat.sqrt n
  have hn_sq : R * R ≤ n := by rw [← sq]; omega
  have hR_le_s : R ≤ s := Nat.le_sqrt.mpr hn_sq
  have h1_le_R : 1 ≤ R := by
    dsimp [R, C]
    exact Nat.mul_pos (by omega) (by omega)
  have hs_pos : 1 ≤ s := h1_le_R.trans hR_le_s
  have hs_sq_le : s * s ≤ n := Nat.sqrt_le n
  have hmul_s : 2 * ℓ + 10 ≤ (2 * ℓ + 10) * s := Nat.le_mul_of_pos_right _ hs_pos
  have hC_s : C * s = 3 * s + (2 * ℓ + 10) * s := by dsimp [C]; ring
  have hlin1 : 3 * s + 2 * ℓ + 10 ≤ C * s := by omega
  have hlin2 : 4 * (K + 1) * (2 * (3 * s + 2 * ℓ + 10)) ≤ n := by
    calc 4 * (K + 1) * (2 * (3 * s + 2 * ℓ + 10))
        = 8 * (K + 1) * (3 * s + 2 * ℓ + 10) := by ring
      _ ≤ 8 * (K + 1) * (C * s) := Nat.mul_le_mul_left _ hlin1
      _ = R * s := by dsimp [R]; ring
      _ ≤ s * s := Nat.mul_le_mul_right s hR_le_s
      _ ≤ n := hs_sq_le
  have hlin3 : 4 * (K + 1) * (2 * (3 * s + 2 * ℓ + 10) * n) ≤ n ^ 2 := by
    calc 4 * (K + 1) * (2 * (3 * s + 2 * ℓ + 10) * n)
        = (4 * (K + 1) * (2 * (3 * s + 2 * ℓ + 10))) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hlin2
      _ = n ^ 2 := by ring
  have hnat : 16 * (K + 1) * extremalEqualDegreePathEdges ℓ n ≤
      (4 * (K + 1) + 1) * n ^ 2 := by
    have hsub := extremalEqualDegreePathEdges_le_subquadratic hℓ n
    change 4 * extremalEqualDegreePathEdges ℓ n ≤ n ^ 2 + 2 * (3 * s + 2 * ℓ + 10) * n at hsub
    nlinarith
  have hreal : (16 * ((K : ℝ) + 1)) * (extremalEqualDegreePathEdges ℓ n : ℝ) ≤
      (4 * ((K : ℝ) + 1) + 1) * (n : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < 16 * ((K : ℝ) + 1) := by positivity
  have hinv_le : (1 : ℝ) / (16 * ((K : ℝ) + 1)) ≤ ε := by
    have h1 : (1 : ℝ) / (16 * ((K : ℝ) + 1)) ≤ 1 / ((K : ℝ) + 1) := by
      gcongr
      linarith
    exact h1.trans hK.le
  have hdiv : (extremalEqualDegreePathEdges ℓ n : ℝ) ≤
      (1 / 4 + 1 / (16 * ((K : ℝ) + 1))) * (n : ℝ) ^ 2 := by
    rw [← sub_nonneg]
    have hid : (1 / 4 + 1 / (16 * ((K : ℝ) + 1))) * (n : ℝ) ^ 2 -
        (extremalEqualDegreePathEdges ℓ n : ℝ) =
        ((4 * ((K : ℝ) + 1) + 1) * (n : ℝ) ^ 2 -
          (16 * ((K : ℝ) + 1)) * (extremalEqualDegreePathEdges ℓ n : ℝ)) /
          (16 * ((K : ℝ) + 1)) := by
      field_simp
      ring
    rw [hid]
    exact div_nonneg (sub_nonneg.mpr hreal) hden_pos.le
  have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
  nlinarith

end AsymptoticUpperBound

section AsymptoticTightness

/-- Quantitative asymptotic tightness for odd path lengths: for every odd `ℓ` and every
`ε > 0`, we have `(1 / 4 - ε) * n ^ 2 ≤ p_ℓ(n)` for all sufficiently large `n`. -/
theorem odd_asymptotic_lower_bound {ℓ : ℕ} (hodd : Odd ℓ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 / 4 - ε) * (n : ℝ) ^ 2 ≤ (extremalEqualDegreePathEdges ℓ n : ℝ) := by
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K + 2, fun n hn ↦ ?_⟩
  have h4p_nat : n ^ 2 ≤ 4 * extremalEqualDegreePathEdges ℓ n + 4 := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm_eq : n = 2 * m := by omega
      have hm_pos : 1 ≤ m := by omega
      have hlow := odd_even_vertices_lower_bound_extremalEqualDegreePathEdges hm_pos hodd
      have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
      have hsq : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
      rw [hm_eq]
      omega
    · have hlow := odd_lower_bound_extremalEqualDegreePathEdges m hodd
      have hsq : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
      rw [hm]
      omega
  have h4p_real : (n : ℝ) ^ 2 ≤ 4 * (extremalEqualDegreePathEdges ℓ n : ℝ) + 4 := by
    exact_mod_cast h4p_nat
  have hnK : ((K : ℝ) + 1) ≤ (n : ℝ) := by
    have : K + 1 ≤ n := by omega
    exact_mod_cast this
  have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hn2_ge : (K : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
    nlinarith
  have h4_le : (1 : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) < ε * ((K : ℝ) + 1) := (div_lt_iff₀ hKpos).mp hK
    have h2 : ε * ((K : ℝ) + 1) ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hn2_ge hε.le
    linarith
  linarith

/-- For every odd `ℓ ≥ 7`, the normalized extremal density `p_ℓ(n) / n ^ 2` converges to `1 / 4`
as `n → ∞`. -/
theorem tendsto_extremalEqualDegreePathEdges_div_sq_odd {ℓ : ℕ} (hℓ : 7 ≤ ℓ) (hodd : Odd ℓ) :
    Tendsto (fun n : ℕ ↦ (extremalEqualDegreePathEdges ℓ n : ℝ) / (n : ℝ) ^ 2)
      atTop (nhds (1 / 4 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := theorem_asymptotic (by omega : 6 ≤ ℓ) (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := odd_asymptotic_lower_bound hodd (ε / 2) (half_pos hε)
  refine ⟨max N₁ (max N₂ 1), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnpos : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    exact sq_pos_of_pos this
  have hub := hN₁ n hn1
  have hlb := hN₂ n hn2
  have hub_div : (extremalEqualDegreePathEdges ℓ n : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 4 + ε / 2 :=
    (div_le_iff₀ hn2_pos).mpr hub
  have hlb_div : 1 / 4 - ε / 2 ≤ (extremalEqualDegreePathEdges ℓ n : ℝ) / (n : ℝ) ^ 2 :=
    (le_div_iff₀ hn2_pos).mpr hlb
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end AsymptoticTightness

section NonVacuity

/-- Concrete non-degenerate intended-domain verification confirming joint satisfiability of the
hypotheses for complete bipartite odd-path avoidance (`K_{4, 5}`, `ℓ = 7`), half-graph even-path
avoidance (`H_5` on `10` vertices, `ℓ = 6`), and the two documented counterexamples. -/
theorem nonvacuity_intended_domain :
    (¬ HasEqualDegreePath (completeBipartiteGraph (Fin 4) (Fin 5)) 7 ∧
      20 ≤ extremalEqualDegreePathEdges 7 9) ∧
    (¬ HasEqualDegreePath (halfGraph 5) 6 ∧
      15 ≤ extremalEqualDegreePathEdges 6 10) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact completeBipartiteGraph_not_hasEqualDegreePath_odd (by decide) ⟨3, rfl⟩
  · have h := odd_lower_bound_extremalEqualDegreePathEdges 4 (ℓ := 7) ⟨3, rfl⟩
    simpa using h
  · exact halfGraph_not_hasEqualDegreePath_even 5 (ℓ := 6) ⟨3, rfl⟩
  · have h := even_lower_bound_extremalEqualDegreePathEdges 5 (ℓ := 6) ⟨3, rfl⟩
    simpa using h

end NonVacuity

end Papers.arxiv_2605_09798
