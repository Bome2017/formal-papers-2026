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

public import Papers.arxiv_2610_18777.RandLowerBoundCore

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomised `k`-Round Demand-Query High-Probability Lower Bound

Formalizes Section 3.4 of "Bipartite Matching with Few Rounds of Demand Queries"
(`arXiv:2610.18777`, `k-round-lb-updated.tex:30-90, 620-1025`):

- `sum_rpow_div_le`: geometric sum bound `∑_{r < k} n^{r/k} ≤ 2 n^{1 - 1/k}`.
- `thm_k_round_lb` (`thm:k-round-lb` and Remark on general failure exponent `c > 0`).
- `lem_query_expectation` (`lem:query-expectation`).
- `thm_random_lb_expectation` (`thm:random-lb-expectation`, expected-size and `2/3`-prob bounds).
- `cor_random_lb_consequences` (`cor:random-lb-consequences`, `k = 1` and
  `Ω(log n / log log n)`-round constant-approximation lower bounds).
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow Cslib.Probability.PMF

/-! ### Geometric Sum and Averaging Helpers -/

/-- Geometric sum bound: when `2 ^ k ≤ n` and `1 ≤ k`, `∑_{r < k} n^{r/k} ≤ 2 * n^{1 - 1/k}`. -/
theorem sum_rpow_div_le {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (h2k : 2 ^ k ≤ n) :
    ∑ r : Fin k, (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)) ≤
      2 * (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) := by
  set x : ℝ := (n : ℝ) ^ ((1 : ℝ) / (k : ℝ))
  have hx_ge2 : (2 : ℝ) ≤ x := by
    have h2k_r : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h2k
    have hpow := Real.rpow_le_rpow (by positivity) h2k_r (by positivity : 0 ≤ (1 : ℝ) / k)
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num)] at hpow
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
    rwa [this, Real.rpow_one] at hpow
  have hterm : ∀ r : Fin k, (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)) = x ^ r.1 := fun r ↦ by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)]
    congr 1; ring
  have hx_pow_k : x ^ k = (n : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hx_sub : (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) = (n : ℝ) / x := by
    dsimp only [x]
    rw [Real.rpow_sub (by positivity : (0 : ℝ) < n), Real.rpow_one]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ x ^ r) k, geom_sum_eq (by linarith : x ≠ 1), hx_pow_k,
    hx_sub]
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  rw [div_le_iff₀ hx1_pos]
  have h1 : (n : ℝ) / x * (x - 1) = (n : ℝ) - (n : ℝ) / x := by field_simp
  have h2 : (n : ℝ) / x ≤ (n : ℝ) / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hx_ge2
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Linearity of `pmfExpect` over finite sums. -/
theorem pmfExpect_sum {Ω ι : Type*} [Fintype Ω] (p : PMF Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    pmfExpect p (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, pmfExpect p (f i) := by
  simp_rw [pmfExpect_eq_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- Averaging on a high-probability event: if `f ≥ 0`, `E_μ[f] ≤ M`, and `Pr_μ[H] ≥ c > 0`,
then there exists `x ∈ H` with `f x ≤ M / c`. -/
theorem exists_mem_le_of_expect_le {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (H : Set α) {M c : ℝ} (hf : ∀ x, 0 ≤ f x) (hexp : pmfExpect μ f ≤ M) (hc : 0 < c)
    (hH : c ≤ pmfProb μ H) :
    ∃ x ∈ H, f x ≤ M / c := by
  classical
  by_contra hall
  push Not at hall
  set S : Finset α := Finset.univ.filter fun x ↦ x ∈ H ∧ 0 < (μ x).toReal
  have hprob_S : pmfProb μ H = ∑ x ∈ S, (μ x).toReal := by
    rw [pmfProb_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxH : x ∈ H
    · by_cases hpos : 0 < (μ x).toReal
      · simp [hxH, hpos]
      · have h0 : (μ x).toReal = 0 := le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
        simp [hxH, h0]
    · simp [hxH]
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hprob_S
    linarith
  have hlt : ∑ x ∈ S, (μ x).toReal * (M / c) < ∑ x ∈ S, (μ x).toReal * f x := by
    refine Finset.sum_lt_sum_of_nonempty hSne fun x hx ↦ ?_
    rcases (Finset.mem_filter.mp hx).2 with ⟨hxH, hpos⟩
    exact mul_lt_mul_of_pos_left (hall x hxH) hpos
  have hle_exp : ∑ x ∈ S, (μ x).toReal * f x ≤ pmfExpect μ f := by
    rw [pmfExpect_eq_sum]
    refine Finset.sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hf x)
  have hmul_S : ∑ x ∈ S, (μ x).toReal * (M / c) = pmfProb μ H * (M / c) := by
    rw [← Finset.sum_mul, hprob_S]
  have hM_nn : 0 ≤ M := (pmfExpect_nonneg μ hf).trans hexp
  have hge_M : M ≤ pmfProb μ H * (M / c) := by
    have h1 := mul_le_mul_of_nonneg_right hH (div_nonneg hM_nn hc.le)
    have h2 : c * (M / c) = M := mul_div_cancel₀ M hc.ne'
    linarith
  linarith

/-- For `n ≥ 100`, `1 / 4 ≤ pmfProb μ {G | n / 10 ≤ maxMatchingSize G.graph}` under
`layeredConfigDist` whenever `k * α ≤ 1 / 2`. -/
theorem large_matching_prob_ge_quarter {n k : ℕ} (hn : 100 ≤ n) (hk : 1 ≤ k)
    (α : ℝ) (hα0 : 0 ≤ α) (hkα : (k : ℝ) * α ≤ 1 / 2) :
    (1 / 4 : ℝ) ≤ pmfProb (layeredConfigDist (n := n) (k := k) (by omega) α hα0 (by linarith))
      {ω | (n : ℝ) / 10 ≤ (maxMatchingSize ω.graph : ℝ)} := by
  set μ := layeredConfigDist (n := n) (k := k) (by omega) α hα0 (by linarith)
  have hlm := lem_large_matching hn hk α hα0 hkα
  have hcomp := pmfProb_compl μ {ω | (maxMatchingSize ω.graph : ℝ) < (n : ℝ) / 10}
  have hset : ({ω : LayeredConfig n k | (maxMatchingSize ω.graph : ℝ) < (n : ℝ) / 10})ᶜ =
      {ω : LayeredConfig n k | (n : ℝ) / 10 ≤ (maxMatchingSize ω.graph : ℝ)} := by
    ext ω; simp [not_lt]
  rw [hset] at hcomp
  have hexp_le : 2 * Real.exp (-(n : ℝ) / 100) ≤ 3 / 4 := by
    have h1 : Real.exp (-(n : ℝ) / 100) ≤ Real.exp (-1) := by
      apply Real.exp_le_exp.mpr
      have hn100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp (-1) ≤ 3 / 8 := by
      rw [Real.exp_neg]
      have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      linarith
    linarith
  linarith

/-- The complete bipartite graph `K_{n,n}` has maximum matching size `n`. -/
theorem maxMatchingSize_complete (n : ℕ) :
    maxMatchingSize (fun _ : Fin n × Fin n ↦ true) = n := by
  apply le_antisymm (maxMatchingSize_le_n _)
  let M : Finset (Fin n × Fin n) := Finset.univ.image fun i : Fin n ↦ (i, i)
  have hM : IsMatching (fun _ : Fin n × Fin n ↦ true) M := by
    refine ⟨fun _ _ ↦ rfl, ?_, ?_⟩
    · intro u v₁ v₂ h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨i₁, _, he₁⟩
      rcases Finset.mem_image.mp h₂ with ⟨i₂, _, he₂⟩
      have ha : i₁ = u := congrArg Prod.fst he₁
      have hb : i₁ = v₁ := congrArg Prod.snd he₁
      have hc : i₂ = u := congrArg Prod.fst he₂
      have hd : i₂ = v₂ := congrArg Prod.snd he₂
      exact hb.symm.trans (ha.trans (hc.symm.trans hd))
    · intro u₁ u₂ v h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨i₁, _, he₁⟩
      rcases Finset.mem_image.mp h₂ with ⟨i₂, _, he₂⟩
      have ha : i₁ = u₁ := congrArg Prod.fst he₁
      have hb : i₁ = v := congrArg Prod.snd he₁
      have hc : i₂ = u₂ := congrArg Prod.fst he₂
      have hd : i₂ = v := congrArg Prod.snd he₂
      exact ha.symm.trans (hb.trans (hd.symm.trans hc))
  have hcard : M.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]
  have h1 := card_le_maxMatchingSize_of_isMatching hM
  rwa [hcard] at h1

/-! ### High-Probability Lower Bound (`thm:k-round-lb`) -/

/-- **Theorem `thm:k-round-lb`** (`k-round-lb-updated.tex:30` & Remark on general failure exponent
`c > 0`, `k-round-lb-updated.tex:959`):
Let `c > 0`, `c₀ ≥ 1`, `n ≥ 100`, `1 ≤ k`, `2 ^ k ≤ n`, `-1 ≤ δ ≤ 1 / k`, and
`β := 1 / (2 k) - δ / 2`. Let `alg` be any randomised `k`-round demand-query algorithm with
`q ≤ c₀ n^{1+δ}` queries per round. Then there exists an input graph `G` with
`maxMatchingSize G ≥ n / 10` such that, for the explicit output threshold
`B := (34 * (c + 6) * c₀ + 12) * (k * n^{1 - β} * √(log n) + k * log n)`,
`Pr[validMatchingSize G (alg G) > B] ≤ 4 * (2 * c₀ * k + k + 2) * n^{-c - 4}`. -/
theorem thm_k_round_lb {n k q : ℕ} {Ω : Type*} [Fintype Ω]
    (hn : 100 ≤ n) (hk : 1 ≤ k) (h2k : 2 ^ k ≤ n)
    {δ c c₀ : ℝ} (_hδ_lo : -1 ≤ δ) (hδ_hi : δ ≤ 1 / (k : ℝ))
    (hc : 0 < c) (hc₀ : 1 ≤ c₀)
    (hq : (q : ℝ) ≤ c₀ * (n : ℝ) ^ (1 + δ))
    (alg : RandDemandAlg n k q Ω (Finset (Fin n × Fin n))) :
    let β : ℝ := 1 / (2 * (k : ℝ)) - δ / 2
    let B : ℝ := (34 * (c + 6) * c₀ + 12) *
      ((k : ℝ) * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ)) + (k : ℝ) * Real.log (n : ℝ))
    ∃ G : BipartiteGraph n,
      (n : ℝ) / 10 ≤ (maxMatchingSize G : ℝ) ∧
      pmfProb alg.dist {ω | B < (validMatchingSize G ((alg.alg ω).eval G) : ℝ)} ≤
        4 * (2 * c₀ * (k : ℝ) + (k : ℝ) + 2) * (n : ℝ) ^ (-(c + 4)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      linarith
    have := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.one_le_sqrt]; exact hlog_ge1
  set β : ℝ := 1 / (2 * (k : ℝ)) - δ / 2
  set α : ℝ := (n : ℝ) ^ (-β) * Real.sqrt (Real.log (n : ℝ))
  set B : ℝ := (34 * (c + 6) * c₀ + 12) *
    ((k : ℝ) * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ)) + (k : ℝ) * Real.log (n : ℝ))
  have hβ_nn : 0 ≤ β := by
    dsimp only [β]
    have : δ / 2 ≤ 1 / (2 * (k : ℝ)) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      calc
        δ / 2 ≤ (1 / (k : ℝ)) / 2 := div_le_div_of_nonneg_right hδ_hi (by norm_num)
        _ = 1 / (2 * (k : ℝ)) := by ring
    linarith
  have hnkα : (n : ℝ) * (k : ℝ) * α =
      (k : ℝ) * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ)) := by
    dsimp only [α]
    have : (n : ℝ) * (n : ℝ) ^ (-β) = (n : ℝ) ^ (1 - β) := by
      rw [mul_comm, ← Real.rpow_add_one hnpos.ne']; congr 1; ring
    calc
      (n : ℝ) * (k : ℝ) * ((n : ℝ) ^ (-β) * Real.sqrt (Real.log (n : ℝ)))
          = (k : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-β)) * Real.sqrt (Real.log (n : ℝ)) := by ring
      _ = (k : ℝ) * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ)) := by rw [this]
  by_cases hregime : (k : ℝ) * α ≤ 1 / 2
  · have hα0 : 0 ≤ α := by positivity
    have hkα1 : (k : ℝ) * α ≤ 1 := by linarith
    set μ := layeredConfigDist (n := n) (k := k) hn1 α hα0 hkα1
    set P : ℝ := (2 * c₀ * (k : ℝ) + (k : ℝ) + 2) * (n : ℝ) ^ (-(c + 4))
    have hdet_bound : ∀ det : DetDemandAlg n (Finset (Fin n × Fin n)) k q,
        pmfProb μ {G : LayeredConfig n k | B < (validMatchingSize G.graph (det.eval G.graph) : ℝ)} ≤
          P := by
      intro det
      let tOf : Fin k → ℕ := fun r ↦
        ⌈4 * (c + 6) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β) * Real.sqrt (Real.log (n : ℝ))⌉₊
      set E_D : Set (LayeredConfig n k) :=
        {G | 2 * (n : ℝ) * (k : ℝ) * α + 2 * (c + 4) * Real.log (n : ℝ) < (G.denseSet.card : ℝ)}
      set E_NO : Fin k → Set (LayeredConfig n k) := fun r ↦
        {G | 2 * (q : ℝ) * (tOf r : ℝ) / (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) <
          ((noRemovedSet det r.1 r.isLt G.graph).card : ℝ)}
      set E_YES : Fin k → Set (LayeredConfig n k) := fun r ↦
        {G | 2 * (q : ℝ) * (tOf r : ℝ) / (n : ℝ) + 2 * (c + 4) * Real.log (n : ℝ) <
          (((yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet).card : ℝ)}
      set E_U : Set (LayeredConfig n k) :=
        {G | IsMatching G.graph (det.eval G.graph) ∧
          2 + 2 * (c + 4) * Real.log (n : ℝ) <
            (((uncertOutputEdges det G.graph).filter fun e ↦ e.2 ∈ G.sparseSet).card : ℝ)}
      have hcover : {G : LayeredConfig n k |
          B < (validMatchingSize G.graph (det.eval G.graph) : ℝ)} ⊆
          E_D ∪ (⋃ r ∈ (Finset.univ : Finset (Fin k)), E_NO r) ∪
          (⋃ r ∈ (Finset.univ : Finset (Fin k)), E_YES r) ∪ E_U := by
        intro G hW
        by_contra hnot
        simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
        rcases hnot with ⟨⟨⟨hD, hNO⟩, hYES⟩, hU⟩
        have hD' : (G.denseSet.card : ℝ) ≤
            2 * (n : ℝ) * (k : ℝ) * α + 2 * (c + 4) * Real.log (n : ℝ) := not_lt.mp hD
        have hNO' : ∀ r : Fin k, ((noRemovedSet det r.1 r.isLt G.graph).card : ℝ) ≤
            2 * (q : ℝ) * (tOf r : ℝ) / (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) :=
          fun r ↦ not_lt.mp (hNO r (Finset.mem_univ r))
        have hYES' : ∀ r : Fin k,
            (((yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet).card : ℝ) ≤
            2 * (q : ℝ) * (tOf r : ℝ) / (n : ℝ) + 2 * (c + 4) * Real.log (n : ℝ) :=
          fun r ↦ not_lt.mp (hYES r (Finset.mem_univ r))
        by_cases hM : IsMatching G.graph (det.eval G.graph)
        · have hU' : (((uncertOutputEdges det G.graph).filter
              fun e ↦ e.2 ∈ G.sparseSet).card : ℝ) ≤ 2 + 2 * (c + 4) * Real.log (n : ℝ) := by
            by_contra hgt
            push Not at hgt
            exact hU ⟨hM, hgt⟩
          have hcharge : (validMatchingSize G.graph (det.eval G.graph) : ℝ) ≤
              (G.denseSet.card : ℝ) +
              (∑ r : Fin k, ((noRemovedSet det r.1 r.isLt G.graph).card : ℝ)) +
              (∑ r : Fin k,
                (((yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet).card : ℝ)) +
              (((uncertOutputEdges det G.graph).filter fun e ↦ e.2 ∈ G.sparseSet).card : ℝ) := by
            exact_mod_cast validMatchingSize_le_charge det G
          have ht_le : ∀ r : Fin k, (tOf r : ℝ) ≤
              5 * (c + 6) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β) *
                Real.sqrt (Real.log (n : ℝ)) := by
            intro r
            dsimp only [tOf]
            have hbase : 1 ≤ (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β) *
                Real.sqrt (Real.log (n : ℝ)) := by
              have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β) :=
                Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
              nlinarith
            have hceil := (Nat.ceil_lt_add_one (by positivity :
              0 ≤ 4 * (c + 6) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β) *
                Real.sqrt (Real.log (n : ℝ)))).le
            nlinarith
          have hbal : 1 + δ + β - 1 / (k : ℝ) = 1 - β := by dsimp only [β]; ring
          have hNO_each : ∀ r : Fin k,
              2 * (q : ℝ) * (tOf r : ℝ) / (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) ≤
              10 * (c + 6) * c₀ * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ)) := by
            intro r
            have hpow_eq : (n : ℝ) ^ (1 + δ) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β) /
                (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) = (n : ℝ) ^ (1 - β) := by
              rw [← Real.rpow_add hnpos, ← Real.rpow_sub hnpos]
              congr 1; push_cast
              have : (r.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ) = ((r.1 : ℝ) + 1) / (k : ℝ) := by ring
              linarith [hbal]
            have hnum : 2 * (q : ℝ) * (tOf r : ℝ) ≤
                10 * (c + 6) * c₀ *
                  ((n : ℝ) ^ (1 + δ) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β)) *
                  Real.sqrt (Real.log (n : ℝ)) := by
              have hqt := mul_le_mul hq (ht_le r) (Nat.cast_nonneg _) (by positivity)
              have hmul := mul_le_mul_of_nonneg_left hqt (by norm_num : (0 : ℝ) ≤ 2)
              linarith
            calc
              2 * (q : ℝ) * (tOf r : ℝ) / (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ))
                  ≤ (10 * (c + 6) * c₀ *
                      ((n : ℝ) ^ (1 + δ) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β)) *
                      Real.sqrt (Real.log (n : ℝ))) /
                    (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ = 10 * (c + 6) * c₀ *
                    ((n : ℝ) ^ (1 + δ) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β) /
                      (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ))) *
                    Real.sqrt (Real.log (n : ℝ)) := by ring
              _ = 10 * (c + 6) * c₀ * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ)) := by
                    rw [hpow_eq]
          have hNO_sum : ∑ r : Fin k, ((noRemovedSet det r.1 r.isLt G.graph).card : ℝ) ≤
              10 * (c + 6) * c₀ * (k : ℝ) * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ)) := by
            calc
              ∑ r : Fin k, ((noRemovedSet det r.1 r.isLt G.graph).card : ℝ)
                  ≤ ∑ _r : Fin k,
                      (10 * (c + 6) * c₀ * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ))) :=
                    Finset.sum_le_sum fun r _ ↦ (hNO' r).trans (hNO_each r)
              _ = 10 * (c + 6) * c₀ * (k : ℝ) * (n : ℝ) ^ (1 - β) *
                    Real.sqrt (Real.log (n : ℝ)) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          have hYES_each : ∀ r : Fin k, 2 * (q : ℝ) * (tOf r : ℝ) / (n : ℝ) ≤
              10 * (c + 6) * c₀ * (n : ℝ) ^ (δ + β) * Real.sqrt (Real.log (n : ℝ)) *
                (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)) := by
            intro r
            have hpow_eq : (n : ℝ) ^ (1 + δ) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β) / (n : ℝ) =
                (n : ℝ) ^ (δ + β) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)) := by
              rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos, ← Real.rpow_sub_one hnpos.ne']
              congr 1; ring
            have hnum : 2 * (q : ℝ) * (tOf r : ℝ) ≤
                10 * (c + 6) * c₀ *
                  ((n : ℝ) ^ (1 + δ) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β)) *
                  Real.sqrt (Real.log (n : ℝ)) := by
              have hqt := mul_le_mul hq (ht_le r) (Nat.cast_nonneg _) (by positivity)
              have hmul := mul_le_mul_of_nonneg_left hqt (by norm_num : (0 : ℝ) ≤ 2)
              linarith
            calc
              2 * (q : ℝ) * (tOf r : ℝ) / (n : ℝ)
                  ≤ (10 * (c + 6) * c₀ *
                      ((n : ℝ) ^ (1 + δ) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β)) *
                      Real.sqrt (Real.log (n : ℝ))) / (n : ℝ) :=
                  div_le_div_of_nonneg_right hnum hnpos.le
              _ = 10 * (c + 6) * c₀ *
                    ((n : ℝ) ^ (1 + δ) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β) / (n : ℝ)) *
                    Real.sqrt (Real.log (n : ℝ)) := by ring
              _ = 10 * (c + 6) * c₀ * (n : ℝ) ^ (δ + β) * Real.sqrt (Real.log (n : ℝ)) *
                    (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)) := by rw [hpow_eq]; ring
          have hYES_sum : ∑ r : Fin k,
              (((yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet).card : ℝ) ≤
              20 * (c + 6) * c₀ * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ)) +
              2 * (c + 4) * (k : ℝ) * Real.log (n : ℝ) := by
            calc
              ∑ r : Fin k, (((yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet).card : ℝ)
                  ≤ ∑ r : Fin k, (10 * (c + 6) * c₀ * (n : ℝ) ^ (δ + β) *
                      Real.sqrt (Real.log (n : ℝ)) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)) +
                      2 * (c + 4) * Real.log (n : ℝ)) :=
                    Finset.sum_le_sum fun r _ ↦ (hYES' r).trans (by linarith [hYES_each r])
              _ = 10 * (c + 6) * c₀ * (n : ℝ) ^ (δ + β) * Real.sqrt (Real.log (n : ℝ)) *
                    (∑ r : Fin k, (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ))) +
                    2 * (c + 4) * (k : ℝ) * Real.log (n : ℝ) := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
              _ ≤ 10 * (c + 6) * c₀ * (n : ℝ) ^ (δ + β) * Real.sqrt (Real.log (n : ℝ)) *
                    (2 * (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) +
                    2 * (c + 4) * (k : ℝ) * Real.log (n : ℝ) := by
                    have hsum := sum_rpow_div_le hn2 hk h2k
                    have hpre : 0 ≤ 10 * (c + 6) * c₀ * (n : ℝ) ^ (δ + β) *
                        Real.sqrt (Real.log (n : ℝ)) := by positivity
                    linarith [mul_le_mul_of_nonneg_left hsum hpre]
              _ = 20 * (c + 6) * c₀ * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ)) +
                    2 * (c + 4) * (k : ℝ) * Real.log (n : ℝ) := by
                    have hpow : (n : ℝ) ^ (δ + β) * (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) =
                        (n : ℝ) ^ (1 - β) := by
                      rw [← Real.rpow_add hnpos]; congr 1; linarith [hbal]
                    have : 10 * (c + 6) * c₀ * (n : ℝ) ^ (δ + β) * Real.sqrt (Real.log (n : ℝ)) *
                        (2 * (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) =
                        20 * (c + 6) * c₀ *
                          ((n : ℝ) ^ (δ + β) * (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) *
                          Real.sqrt (Real.log (n : ℝ)) := by ring
                    rw [this, hpow]
          have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hterm1_nn : 0 ≤ (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ)) := by positivity
          have h20_le : 20 * (c + 6) * c₀ * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ)) ≤
              20 * (c + 6) * c₀ * (k : ℝ) * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ)) := by
            have hfac_nn : 0 ≤ 20 * (c + 6) * c₀ *
                ((n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ))) := by positivity
            have hmul := mul_le_mul_of_nonneg_left hk1_r hfac_nn
            linarith only [hmul]
          have htot : (validMatchingSize G.graph (det.eval G.graph) : ℝ) ≤ B := by
            dsimp only [B]
            rw [show 2 * (n : ℝ) * (k : ℝ) * α = 2 * ((n : ℝ) * (k : ℝ) * α) by ring, hnkα] at hD'
            set T1 : ℝ := (k : ℝ) * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ))
            set T2 : ℝ := (k : ℝ) * Real.log (n : ℝ)
            have hT1_nn : 0 ≤ T1 := by positivity
            have hT2_nn : 0 ≤ T2 := by positivity
            have hT2_ge1 : 1 ≤ T2 := by
              dsimp only [T2]; nlinarith only [hk1_r, hlog_ge1]
            have h1 : 2 ≤ 2 * T2 := by linarith only [hT2_ge1]
            have h2 : 2 * (c + 4) * Real.log (n : ℝ) ≤ 2 * (c + 4) * T2 := by
              have hle : Real.log (n : ℝ) ≤ T2 := by
                dsimp only [T2]; nlinarith only [hk1_r, hlog_pos]
              exact mul_le_mul_of_nonneg_left hle (by linarith only [hc])
            have hc6c0 : 1 ≤ (c + 6) * c₀ := by nlinarith only [hc, hc₀]
            have h3 : 2 * T1 ≤ 2 * (c + 6) * c₀ * T1 := by
              have hle : 2 ≤ 2 * (c + 6) * c₀ := by linarith only [hc6c0]
              exact mul_le_mul_of_nonneg_right hle hT1_nn
            have h4 : (6 * (c + 4) + 2) * T2 ≤ (34 * (c + 6) * c₀ + 12) * T2 := by
              refine mul_le_mul_of_nonneg_right ?_ hT2_nn
              nlinarith only [hc, hc₀]
            have h5 : (32 * (c + 6) * c₀) * T1 ≤ (34 * (c + 6) * c₀ + 12) * T1 := by
              refine mul_le_mul_of_nonneg_right ?_ hT1_nn
              nlinarith only [hc, hc₀]
            have hNO_T1 : ∑ r : Fin k, ((noRemovedSet det r.1 r.isLt G.graph).card : ℝ) ≤
                10 * (c + 6) * c₀ * T1 := by
              dsimp only [T1]; linarith only [hNO_sum]
            have hYES_T1 : ∑ r : Fin k,
                (((yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet).card : ℝ) ≤
                20 * (c + 6) * c₀ * T1 + 2 * (c + 4) * T2 := by
              dsimp only [T1, T2]; linarith only [hYES_sum, h20_le]
            linarith only [hcharge, hD', hU', h1, h2, h3, h4, h5, hNO_T1, hYES_T1]
          change B < (validMatchingSize G.graph (det.eval G.graph) : ℝ) at hW
          linarith only [hW, htot]
        · have h0 : validMatchingSize G.graph (det.eval G.graph) = 0 :=
            validMatchingSize_eq_zero hM
          change B < (validMatchingSize G.graph (det.eval G.graph) : ℝ) at hW
          rw [h0, Nat.cast_zero] at hW
          have hB_nn : 0 ≤ B := by positivity
          linarith
      have hprob_ED : pmfProb μ E_D ≤ (n : ℝ) ^ (-(c + 4)) :=
        (obs_dense_size hn2 α hα0 hregime).1 (c + 4) (by positivity)
      have hprefix_exp : ∀ r : Fin k,
          (q : ℝ) * Real.exp (-((tOf r : ℝ) *
            ((1 / 4 : ℝ) * layerEdgeProb n k ⟨r.1, by omega⟩ * α))) ≤
          c₀ * (n : ℝ) ^ (-(c + 4)) := by
        intro r
        have hr_lt : r.1 < k + 1 := Nat.lt_succ_of_lt r.isLt
        have hq_n2 : (q : ℝ) ≤ c₀ * (n : ℝ) ^ (2 : ℝ) := by
          refine hq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ?_
          have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have h1k : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1_r (by positivity)
          linarith
        have hexp_le : Real.exp (-((tOf r : ℝ) *
            ((1 / 4 : ℝ) * layerEdgeProb n k ⟨r.1, hr_lt⟩ * α))) ≤ (n : ℝ) ^ (-(c + 6)) := by
          rw [Real.rpow_def_of_pos hnpos]
          apply Real.exp_le_exp.mpr
          have ht_ge : 4 * (c + 6) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β) *
              Real.sqrt (Real.log (n : ℝ)) ≤ (tOf r : ℝ) := Nat.le_ceil _
          have hprod_eq : (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β) *
              layerEdgeProb n k ⟨r.1, hr_lt⟩ * (n : ℝ) ^ (-β) = 1 := by
            rw [layerEdgeProb_eq]
            dsimp only
            rw [Real.rpow_add hnpos, Real.rpow_neg hnpos.le]
            have h1 : (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
            have h2 : (n : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
            field_simp
          have hsqrt_sq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) =
              Real.log (n : ℝ) := Real.mul_self_sqrt hlog_pos.le
          have h1 : (c + 6) * Real.log (n : ℝ) ≤
              (tOf r : ℝ) * ((1 / 4 : ℝ) * layerEdgeProb n k ⟨r.1, hr_lt⟩ * α) := by
            have hlep_nn : 0 ≤ layerEdgeProb n k ⟨r.1, hr_lt⟩ :=
              (layerEdgeProb_mem_Icc hn1 ⟨r.1, hr_lt⟩).1
            have hmul := mul_le_mul_of_nonneg_right ht_ge
              (show 0 ≤ (1 / 4 : ℝ) * layerEdgeProb n k ⟨r.1, hr_lt⟩ * α by positivity)
            have hsimp : (4 * (c + 6) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β) *
                Real.sqrt (Real.log (n : ℝ))) *
                ((1 / 4 : ℝ) * layerEdgeProb n k ⟨r.1, hr_lt⟩ * α) =
                (c + 6) * Real.log (n : ℝ) := by
              dsimp only [α]
              calc
                4 * (c + 6) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β) * Real.sqrt (Real.log (n : ℝ)) *
                    ((1 / 4 : ℝ) * layerEdgeProb n k ⟨r.1, hr_lt⟩ *
                      ((n : ℝ) ^ (-β) * Real.sqrt (Real.log (n : ℝ))))
                    = (c + 6) *
                      ((n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ) + β) *
                        layerEdgeProb n k ⟨r.1, hr_lt⟩ * (n : ℝ) ^ (-β)) *
                      (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by ring
                _ = (c + 6) * 1 * Real.log (n : ℝ) := by rw [hprod_eq, hsqrt_sq]
                _ = (c + 6) * Real.log (n : ℝ) := by ring
            linarith
          linarith
        calc
          (q : ℝ) * Real.exp _ ≤ (c₀ * (n : ℝ) ^ (2 : ℝ)) * (n : ℝ) ^ (-(c + 6)) :=
                mul_le_mul hq_n2 hexp_le (Real.exp_pos _).le (by positivity)
          _ = c₀ * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(c + 6))) := by ring
          _ = c₀ * (n : ℝ) ^ (-(c + 4)) := by
                rw [← Real.rpow_add hnpos]; congr 2; ring
      have hslack_exp : Real.exp (-Real.log 2 * (2 * (c + 4) * Real.log (n : ℝ))) ≤
          (n : ℝ) ^ (-(c + 4)) := by
        rw [Real.rpow_def_of_pos hnpos]
        apply Real.exp_le_exp.mpr
        have hlog2 := five_eighths_le_log_two
        have hc4 : 0 ≤ (c + 4) * Real.log (n : ℝ) := by positivity
        nlinarith
      have hprob_NO : pmfProb μ (⋃ r ∈ (Finset.univ : Finset (Fin k)), E_NO r) ≤
          (k : ℝ) * (c₀ * (n : ℝ) ^ (-(c + 4))) := by
        refine (pmfProb_biUnion_le μ _ _).trans ?_
        calc
          ∑ r : Fin k, pmfProb μ (E_NO r) ≤ ∑ _r : Fin k, (c₀ * (n : ℝ) ^ (-(c + 4))) :=
            Finset.sum_le_sum fun r _ ↦
              (lem_negative_removals hn2 hk h2k r.isLt α hα0 hkα1 det (tOf r)).trans
                (hprefix_exp r)
          _ = (k : ℝ) * (c₀ * (n : ℝ) ^ (-(c + 4))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hprob_YES : pmfProb μ (⋃ r ∈ (Finset.univ : Finset (Fin k)), E_YES r) ≤
          (k : ℝ) * (c₀ * (n : ℝ) ^ (-(c + 4)) + (n : ℝ) ^ (-(c + 4))) := by
        refine (pmfProb_biUnion_le μ _ _).trans ?_
        calc
          ∑ r : Fin k, pmfProb μ (E_YES r)
              ≤ ∑ _r : Fin k, (c₀ * (n : ℝ) ^ (-(c + 4)) + (n : ℝ) ^ (-(c + 4))) :=
            Finset.sum_le_sum fun r _ ↦ by
              have h1 := lem_sparse_removals hn2 hk h2k r.isLt α hα0 hkα1 det (tOf r)
                (2 * (c + 4) * Real.log (n : ℝ))
              linarith [hprefix_exp r]
          _ = (k : ℝ) * (c₀ * (n : ℝ) ^ (-(c + 4)) + (n : ℝ) ^ (-(c + 4))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hprob_EU : pmfProb μ E_U ≤ (n : ℝ) ^ (-(c + 4)) :=
        (lem_guessed_edges hn1 hk α hα0 hkα1 det (2 * (c + 4) * Real.log (n : ℝ))).trans hslack_exp
      have hunion := (pmfProb_mono μ hcover).trans
        ((pmfProb_union_le μ _ _).trans
          (add_le_add ((pmfProb_union_le μ _ _).trans
            (add_le_add (pmfProb_union_le μ _ _) le_rfl)) le_rfl))
      have hsum_coeff : (k : ℝ) * (c₀ * (n : ℝ) ^ (-(c + 4))) +
          (k : ℝ) * (c₀ * (n : ℝ) ^ (-(c + 4)) + (n : ℝ) ^ (-(c + 4))) +
          (n : ℝ) ^ (-(c + 4)) + (n : ℝ) ^ (-(c + 4)) = P := by dsimp only [P]; ring
      linarith
    -- Average over `ω ~ alg.dist` and select `G` with `μ(G) ≥ n / 10`.
    have hexp_le : pmfExpect μ (fun G ↦
        pmfProb alg.dist {ω | B < (validMatchingSize G.graph ((alg.alg ω).eval G.graph) : ℝ)}) ≤
        P := by
      have hswap : pmfExpect μ (fun G ↦
          pmfProb alg.dist {ω | B < (validMatchingSize G.graph ((alg.alg ω).eval G.graph) : ℝ)}) =
          pmfExpect alg.dist (fun ω ↦
            pmfProb μ {G | B < (validMatchingSize G.graph ((alg.alg ω).eval G.graph) : ℝ)}) := by
        simp_rw [pmfProb_eq_expect, pmfExpect_eq_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun G _ ↦ by
          simp only [Set.mem_ofPred_eq]; ring
      rw [hswap]
      exact (pmfExpect_mono alg.dist fun ω ↦ hdet_bound (alg.alg ω)).trans_eq
        (pmfExpect_const alg.dist P)
    have hH := large_matching_prob_ge_quarter hn hk α hα0 hregime
    obtain ⟨G₀, hG₀_mem, hG₀_le⟩ := exists_mem_le_of_expect_le μ
      (fun G ↦ pmfProb alg.dist
        {ω | B < (validMatchingSize G.graph ((alg.alg ω).eval G.graph) : ℝ)})
      {G | (n : ℝ) / 10 ≤ (maxMatchingSize G.graph : ℝ)}
      (fun _ ↦ pmfProb_nonneg _ _) hexp_le (by norm_num : (0 : ℝ) < 1 / 4) hH
    refine ⟨G₀.graph, hG₀_mem, ?_⟩
    have hdiv : P / (1 / 4 : ℝ) = 4 * (2 * c₀ * (k : ℝ) + (k : ℝ) + 2) * (n : ℝ) ^ (-(c + 4)) := by
      dsimp only [P]; ring
    linarith
  · -- Trivial regime `k * α > 1 / 2`: take complete bipartite graph `K_{n,n}`; `B > n ≥ W`.
    push Not at hregime
    refine ⟨fun _ ↦ true, ?_, ?_⟩
    · rw [maxMatchingSize_complete]; linarith
    · have hB_gt_n : (n : ℝ) < B := by
        dsimp only [B]
        have h1 : (n : ℝ) / 2 < (k : ℝ) * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ)) := by
          rw [← hnkα]; nlinarith
        have h2 : (0 : ℝ) ≤ (k : ℝ) * Real.log (n : ℝ) := by positivity
        have h3 : (100 : ℝ) ≤ 34 * (c + 6) * c₀ + 12 := by nlinarith
        nlinarith
      have hemp : {ω : Ω | B < (validMatchingSize (fun _ ↦ true)
          ((alg.alg ω).eval (fun _ ↦ true)) : ℝ)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hWle : (validMatchingSize (fun _ ↦ true) ((alg.alg ω).eval (fun _ ↦ true)) : ℝ) ≤
            (n : ℝ) := by
          by_cases hM : IsMatching (fun _ ↦ true) ((alg.alg ω).eval (fun _ ↦ true))
          · rw [validMatchingSize_eq_card hM]
            exact_mod_cast (card_le_maxMatchingSize_of_isMatching hM).trans (maxMatchingSize_le_n _)
          · rw [validMatchingSize_eq_zero hM, Nat.cast_zero]
            exact Nat.cast_nonneg n
        exact hWle.trans hB_gt_n.le
      rw [hemp, pmfProb_empty]
      positivity


end Papers.arxiv_2610_18777
