module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Julien Codsi,
   Matjaž Krnc, Martin Milanič, "Excluding paths and bicliques", arXiv:2607.13995,
   https://arxiv.org/abs/2607.13995. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13995.Defs
public import PaperLib.Combinatorics.ExtremalGraphTheory.BicliqueInducedPath

/-!
# Section 3: Comparison with Hunter et al.

This module formalizes Section 3 of *Excluding paths and bicliques*
(`arXiv:2607.13995`) under standard Lean axioms together with the published external theorem
`SimpleGraph.exists_inducedPath_of_completeBipartiteGraph_free` (Hunter–Milojević–Sudakov–Tomon,
2026).

## Main declarations

* `Papers.arxiv_2607_13995.thm_hunter_induced_path`: induced-path forcing in
  `K_{r,r}`-subgraph-free finite simple graphs with `n ≤ G.pathNumber` and `max r n₀ ≤ n`
  (Theorem 9).
* `Papers.arxiv_2607_13995.thm_doubly_exp_pathNumber_bound`: quantitative doubly-exponential
  upper bound `G.pathNumber < 2 ^ (2 ^ ((G.cliqueNum + 1) ^ c))` for finite
  `{P_s, K_{t,t}}`-free graphs with `1 ≤ s` and `1 ≤ t` (Theorem 10).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.13995`), Section 3
(`\label{sec:Hunter}`, lines 320–358):
* `\label{thm:Hunter}` (lines 325–328) — `thm_hunter_induced_path`.
* Unlabeled quantitative doubly-exponential bound theorem (lines 332–358) —
  `thm_doubly_exp_pathNumber_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13995

open SimpleGraph

/-! ### 1. Hunter–Milojević–Sudakov–Tomon Induced Path Theorem -/

/-- Quantitative induced-path forcing theorem for `K_{r,r}`-subgraph-free finite simple graphs:
there exist `c > 0` and `n₀ ≥ 16` such that for all `2 ≤ r` and `max r n₀ ≤ n`, every
`K_{r,r}`-subgraph-free finite simple graph `G` with `n ≤ G.pathNumber` contains an induced
`pathGraph (m + 1)` with `c * log_2(log_2 n) / (r * log_2(log_2(log_2 n))) ≤ m`. -/
theorem thm_hunter_induced_path :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 16 ≤ n₀ ∧
      ∀ ⦃r n : ℕ⦄, 2 ≤ r → max r n₀ ≤ n →
        ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
          (completeBipartiteGraph (Fin r) (Fin r)).Free G →
          n ≤ G.pathNumber →
          ∃ m : ℕ,
            c * Real.logb 2 (Real.logb 2 (n : ℝ)) /
              ((r : ℝ) * Real.logb 2 (Real.logb 2 (Real.logb 2 (n : ℝ)))) ≤ (m : ℝ) ∧
            Nonempty (pathGraph (m + 1) ↪g G) :=
  SimpleGraph.exists_inducedPath_of_completeBipartiteGraph_free

/-! ### 2. Quantitative Doubly-Exponential Bound on Path Number -/

private def pathGraphEmbCastLE {s n : ℕ} (h : s ≤ n) : pathGraph s ↪g pathGraph n where
  toEmbedding := Fin.castLEEmb h
  map_rel_iff' := by
    intro i j
    simp [pathGraph_adj]

private lemma isEmpty_pathGraph_embedding_mono {V : Type*} {G : SimpleGraph V} {s n : ℕ}
    (hsn : s ≤ n) (hfree : G.IsInducedSubgraphFree (pathGraph s)) :
    ¬ Nonempty (pathGraph n ↪g G) := by
  rintro ⟨e⟩
  have hfalse : IsEmpty (pathGraph s ↪g G) := (isInducedSubgraphFree_iff _ _).mp hfree
  exact hfalse.false (e.comp (pathGraphEmbCastLE hsn))

private lemma cliqueFree_cliqueNum_add_one {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.CliqueFree (G.cliqueNum + 1) := by
  intro T hT
  have hle := hT.isClique.card_le_cliqueNum
  have hcard := hT.card_eq
  omega

private lemma pow_le_two_pow_two_pow {x t c : ℕ} (hx : 1 ≤ x) (htc : t ≤ c) :
    x ^ t ≤ 2 ^ (2 ^ (x ^ c)) := by
  have hpow : x ^ t ≤ x ^ c := Nat.pow_le_pow_right hx htc
  have h1 : x ^ c ≤ 2 ^ (x ^ c) := Nat.lt_two_pow_self.le
  have h2 : 2 ^ (x ^ c) ≤ 2 ^ (2 ^ (x ^ c)) := Nat.lt_two_pow_self.le
  exact hpow.trans (h1.trans h2)

private lemma logb_two_two_pow_two_pow (k : ℕ) :
    Real.logb 2 (Real.logb 2 ((2 ^ (2 ^ k) : ℕ) : ℝ)) = (k : ℝ) := by
  have h1 : ((2 ^ (2 ^ k) : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ k : ℕ) := by push_cast; rfl
  have h2 : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℕ) := by push_cast; rfl
  rw [h1, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, h2, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one]

private lemma exists_exponent_threshold {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ c : ℕ, 1 ≤ c ∧ t ≤ c ∧
      (t : ℝ) + Real.logb 2 (s : ℝ) - Real.logb 2 a ≤ (99 / 100 : ℝ) * (c : ℝ) := by
  have hs_ge_one : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht_ge_one : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlogs_nonneg : 0 ≤ Real.logb 2 (s : ℝ) := Real.logb_nonneg one_lt_two hs_ge_one
  have hloga_nonpos : Real.logb 2 a ≤ 0 := Real.logb_nonpos one_lt_two ha_pos.le ha_le
  set T : ℝ := (t : ℝ) + Real.logb 2 (s : ℝ) - Real.logb 2 a
  have hT_ge_t : (t : ℝ) ≤ T := by linarith
  have hT_ge_one : 1 ≤ T := ht_ge_one.trans hT_ge_t
  obtain ⟨c, hc⟩ := exists_nat_ge ((100 / 99 : ℝ) * T)
  have hmul : T ≤ (99 / 100 : ℝ) * (c : ℝ) := by linarith
  have hc_gt_t : (t : ℝ) < (c : ℝ) := by linarith
  have htc : t ≤ c := Nat.le_of_lt (by exact_mod_cast hc_gt_t)
  have hc1 : 1 ≤ c := ht.trans htc
  exact ⟨c, hc1, htc, hmul⟩

private lemma real_s_le_rpow_formula {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1)
    {s t c : ℕ} (hs : 1 ≤ s) (x : ℝ) (hx : 2 ≤ x)
    (hc_bound : (t : ℝ) + Real.logb 2 (s : ℝ) - Real.logb 2 a ≤ (99 / 100 : ℝ) * (c : ℝ)) :
    (s : ℝ) ≤ a * ((x ^ (c : ℝ)) ^ (99 / 100 : ℝ)) / x ^ (t : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_ge_one : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlogs_nonneg : 0 ≤ Real.logb 2 (s : ℝ) := Real.logb_nonneg one_lt_two hs_ge_one
  have hloga_nonpos : Real.logb 2 a ≤ 0 := Real.logb_nonpos one_lt_two ha_pos.le ha_le
  have hdiff_nonneg : 0 ≤ Real.logb 2 (s : ℝ) - Real.logb 2 a := by linarith
  have hexp_ge : Real.logb 2 (s : ℝ) - Real.logb 2 a ≤ (99 / 100 : ℝ) * (c : ℝ) - (t : ℝ) := by
    linarith
  have hexp_nonneg : 0 ≤ (99 / 100 : ℝ) * (c : ℝ) - (t : ℝ) := hdiff_nonneg.trans hexp_ge
  have h2_rpow_eq :
      a * (2 : ℝ) ^ (Real.logb 2 (s : ℝ) - Real.logb 2 a) = (s : ℝ) := by
    rw [Real.rpow_sub zero_lt_two]
    rw [Real.rpow_logb zero_lt_two one_lt_two.ne' hs_pos]
    rw [Real.rpow_logb zero_lt_two one_lt_two.ne' ha_pos]
    field_simp [ha_pos.ne']
  have hstep1 :
      (2 : ℝ) ^ (Real.logb 2 (s : ℝ) - Real.logb 2 a) ≤
        (2 : ℝ) ^ ((99 / 100 : ℝ) * (c : ℝ) - (t : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two hexp_ge
  have hstep2 :
      (2 : ℝ) ^ ((99 / 100 : ℝ) * (c : ℝ) - (t : ℝ)) ≤
        x ^ ((99 / 100 : ℝ) * (c : ℝ) - (t : ℝ)) :=
    Real.rpow_le_rpow zero_le_two hx hexp_nonneg
  have hmul :
      a * (2 : ℝ) ^ (Real.logb 2 (s : ℝ) - Real.logb 2 a) ≤
        a * x ^ ((99 / 100 : ℝ) * (c : ℝ) - (t : ℝ)) :=
    mul_le_mul_of_nonneg_left (hstep1.trans hstep2) ha_pos.le
  rw [h2_rpow_eq] at hmul
  have hrewrite :
      a * x ^ ((99 / 100 : ℝ) * (c : ℝ) - (t : ℝ)) =
        a * ((x ^ (c : ℝ)) ^ (99 / 100 : ℝ)) / x ^ (t : ℝ) := by
    rw [Real.rpow_sub hx_pos, ← Real.rpow_mul hx_pos.le, mul_comm (c : ℝ) (99 / 100 : ℝ),
      mul_div_assoc]
  exact hrewrite ▸ hmul

/-- Quantitative doubly-exponential upper bound on the path number of `{P_s, K_{t,t}}`-free
finite simple graphs: for positive integers `s` and `t`, there exists `c ≥ 1` such that every
finite `{P_s, K_{t,t}}`-free simple graph `G` satisfies
`G.pathNumber < 2 ^ (2 ^ ((G.cliqueNum + 1) ^ c))`. -/
theorem thm_doubly_exp_pathNumber_bound {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      IsPathBicliqueFree G s t →
      G.pathNumber < 2 ^ (2 ^ ((G.cliqueNum + 1) ^ c)) := by
  obtain ⟨a, ha_pos, ha_le, hrpow⟩ :=
    SimpleGraph.exists_inducedPath_rpow_of_completeBipartiteGraph_free
  obtain ⟨c, hc1, htc, hc_bound⟩ := exists_exponent_threshold ha_pos ha_le hs ht
  refine ⟨c, hc1, fun {V} _ G hG ↦ ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [G.pathNumber_of_isEmpty]
    exact Nat.two_pow_pos _
  · have hω_ne : G.cliqueNum ≠ 0 := G.cliqueNum_ne_zero_of_finite
    set x : ℕ := G.cliqueNum + 1
    have hx2 : 2 ≤ x := by omega
    set r : ℕ := x ^ t
    have hr2 : 2 ≤ r := by
      have hpow1 : x ≤ x ^ t := by
        simpa [pow_one] using Nat.pow_le_pow_right (by omega) ht
      exact hx2.trans hpow1
    have hcf : G.CliqueFree x := cliqueFree_cliqueNum_add_one G
    have hfree : (completeBipartiteGraph (Fin r) (Fin r)).Free G :=
      completeBipartiteGraph_free_of_isInducedSubgraphFree (by omega : 1 ≤ x) ht hcf
        (isPathBicliqueFree_iff.mp hG).2
    by_contra! hnot
    set n : ℕ := 2 ^ (2 ^ (x ^ c))
    have hn_le : n ≤ G.pathNumber := hnot
    have hrn : r ≤ n := pow_le_two_pow_two_pow (by omega : 1 ≤ x) htc
    obtain ⟨m, hm_le, hm_emb⟩ := hrpow hr2 hrn G hfree hn_le
    have hlog_eq : Real.logb 2 (Real.logb 2 (n : ℝ)) = (x : ℝ) ^ (c : ℝ) := by
      dsimp [n]
      rw [logb_two_two_pow_two_pow (x ^ c)]
      push_cast
      rw [Real.rpow_natCast]
    have hr_cast : (r : ℝ) = (x : ℝ) ^ (t : ℝ) := by
      dsimp [r]
      push_cast
      rw [Real.rpow_natCast]
    have hs_real : (s : ℝ) ≤ (m : ℝ) := by
      have hx_real : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
      have hs_chain := real_s_le_rpow_formula ha_pos ha_le hs (x : ℝ) hx_real hc_bound
      rw [← hlog_eq, ← hr_cast] at hs_chain
      exact hs_chain.trans hm_le
    have hsm : s ≤ m := by exact_mod_cast hs_real
    have hs_succ : s ≤ m + 1 := Nat.le_succ_of_le hsm
    exact isEmpty_pathGraph_embedding_mono hs_succ (isPathBicliqueFree_iff.mp hG).1 hm_emb

end Papers.arxiv_2607_13995
