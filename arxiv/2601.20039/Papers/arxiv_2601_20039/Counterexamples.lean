module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedat Levi Alev, Uriya A. First,
   "Hypergraph Samplers: Typical and Worst Case Behavior", arXiv:2601.20039,
   https://arxiv.org/abs/2601.20039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20039.AnalyticFkr
public import Papers.arxiv_2601_20039.AnalyticOptimization
public import Papers.arxiv_2601_20039.MeetingAndEdges
public import Papers.arxiv_2601_20039.TypicalCase
public import Papers.arxiv_2601_20039.VertexBounds

import PaperLib.Probability.Distributions.HypergeometricBinomialLower
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Data.Nat.Choose.Central

/-!
# Machine-Checked Counterexamples for Statement Discrepancies in `arXiv:2601.20039`

This module provides concrete, unconditional counterexamples on the canonical hypergraph,
probability, disperser, and optimization carriers demonstrating that each compiled-source statement
adjustment recorded in `Papers/arxiv_2601_20039/README.md` for `arXiv:2601.20039` is
mathematically necessary under all standing hypotheses of the paper:

1. `counterexample_binhyp_lower_bound`: the population-variance condition `1 ≤ n * p * (1 - p)` is
   insufficient for the `(1 / 28) * (k - 1) / (n - 1)` normalized total variation lower bound
   between `hypergeometricMeasure n m k` and `binomial k p` (requiring `1 ≤ k * p * (1 - p)`).
2. `counterexample_typical_maxDeg_sub_one`: on a single-edge `2`-uniform hypergraph (`D = 1`) on
   `Fin 16000`, replacing `D / |E|` by `(D - 1) / |E|` in the typical hypergeometric convergence
   bound yields an upper bound `< 1` for an event of probability `1`.
3. `counterexample_cor_thm0_threshold`: on a `2`-uniform matching of `90001` disjoint edges on
   `Fin (2 * 10 ^ 23)`, using `|V| ^ (-(1 - α) / 2)` in place of `(|E| / D) ^ (-(1 - α) / 2)` for
   typical disjointness gives probability `1` while the stated right-hand side is strictly `< 1`.
4. `counterexample_uniform_confiner_binomial_typo`: on the complete `2`-uniform hypergraph on
   `Fin 10` at `p = 1 / 2`, the hypergraph is a `(2 / 9, 1 / 2)`-confiner, whereas the printed
   expression `(n.choose k)⁻¹ * (n - k).choose (⌊p n⌋ - k)` evaluates to `56 / 45 > 1 > 2 / 9`.
5. `counterexample_f_kr_decrease_sign_and_k_one`: at `k = 1` (or `r * k = 1`), `f_kr` reduces to the
   identity with constant derivative `1 / (r * k)` and zero variation in `r`, while for `k = 2` and
   `1 = r < r' = 2` at `x = 1 / 2`, `f_kr 2 2 (1 / 2) < f_kr 2 1 (1 / 2)`.
6. `counterexample_hard_optimization_zero_weight`: at `u = ![1, 0]` and `x = ![3, 4]`, equality
   `optF u x r γ = f_kr k r δ` holds despite `x 0 ≠ x 1`, necessitating restriction to `0 < u i`.
7. `counterexample_edge_fraction_show_missing_factor`: on the `2`-regular `4`-cycle on `Fin 4` at
   `γ = 3 / 4`, omitting the `(1 - γ)` factor produces `21 / 16 > 1` as a lower bound on a
   confined-edge fraction bounded above by `1`.
8. `counterexample_disp_lower_bound_show_lu_one`: for `u = 1`, `d = 1`, and `m = n + 1`
   (`L * U = 1`), bit-appending gives a `(n - 1, 1 / 2 + ε̃)`-disperser for every `ε̃ > 0` with
   bounded seed length `d = 1` even as `-log₂ ε̃ → ∞`.
9. `counterexample_vertex_expander_k_one`: for `k = 1`, singleton hyperedges on `Fin n` satisfy the
   vertex expansion hypothesis at `ε = δ = 1 - (1 - δ) ^ 1` for every `n ≥ 1`, refuting any strictly
   positive subtraction term `c * δ ^ 2 * (1 - δ) / (r * k)`.
10. `counterexample_disp_to_conf_missing_eps_edges`: on `Fin 12` with two disjoint `3`-edges at
    `p = 1 / 10` (`⌊p n⌋ = 1`), `IsConfiner H ε (1 / 10)` holds for all `ε > 0`, refuting any
    `c * k⁻¹ * ε⁻¹ * log ((1 - p)⁻¹)` lower bound on `sparsity H` without `1 ≤ ε * #H.edges`.
11. `counterexample_disp_to_conf_random_const_boundary`: at `ε = exp (-(1 - p) * k + 1)`, the
    denominator `k - (1 - p)⁻¹ * (log (ε⁻¹) + 1)` vanishes identically, and is positive iff
    `exp (-(1 - p) * k + 1) < ε`.
12. `counterexample_vertex_upper_bound_mu_gt`: on `Fin (2 ^ 768)` with `2 ^ 128` disjoint blocks of
    size `2 ^ 640` and `2 ^ 767 - 2 ^ 128` empty edges at `α = 0`, `β = 5 / 6`, `γ = 1 / 2`,
    `η = 1 / 8` (`μ = 1 / 32 > 0 > 1 - β - 2 * η`), vertex coverage concentrates near `1 / 2` so the
    stated upper-tail event has probability `< 3 / 4 < 1 - vertexBoundB_flip k r γ * n ^ (-μ)`.
13. `counterexample_rk_m_ineq_direction`: whenever `p ∈ (0, 1)` and
    `0 < ε < exp (-(1 - p) * k + 1)`, the un-flipped inequality
    `r * k ≤ ε⁻¹ * (log ((1 - p)⁻¹) + 1) + (r / (1 - p)) * (log (ε⁻¹) + 1)` printed in
    `RM:limit_of_rand_disp` holds for every `r > 0` rather than having no `r > 0` solution.
14. `counterexample_markov_modified_b_one`: at `b = 1` with `S = ∅`, `P(S) ≥ 1 - b` holds while
    `P((X ≥ E[X] - 2 b) ∧ S) = 0`, requiring `b < 1` in `LM:Markov-modified`.

## Main declarations

- `counterexample_binhyp_lower_bound`
- `counterexample_typical_maxDeg_sub_one`
- `counterexample_cor_thm0_threshold`
- `counterexample_uniform_confiner_binomial_typo`
- `counterexample_f_kr_decrease_sign_and_k_one`
- `counterexample_hard_optimization_zero_weight`
- `counterexample_edge_fraction_show_missing_factor`
- `counterexample_disp_lower_bound_show_lu_one`
- `counterexample_vertex_expander_k_one`
- `counterexample_disp_to_conf_missing_eps_edges`
- `counterexample_disp_to_conf_random_const_boundary`
- `counterexample_vertex_upper_bound_mu_gt`
- `counterexample_rk_m_ineq_direction`

## Source correspondence

`main.tex` (`arXiv:2601.20039`):
- `\label{thm:binhyp}` (§2.1): `counterexample_binhyp_lower_bound`.
- `\label{cl:tent}`, `\label{thm:dist}` (§3):
  `counterexample_typical_maxDeg_sub_one`.
- `\label{cor:thm0}` (§3): `counterexample_cor_thm0_threshold`.
- `\label{cor:conf_lowerbound_main}` (§3.4) & `\label{TH:worst_error_confine}` (§1.3.1):
  `counterexample_uniform_confiner_binomial_typo`.
- `\label{PR:derivative}`, `\label{LM:f-k-r-decrease-in-r}` (§6.2):
  `counterexample_f_kr_decrease_sign_and_k_one`.
- `\label{LM:hard-optimization-core}`, `\label{TH:hard-optimization}` (§6.1):
  `counterexample_hard_optimization_zero_weight`.
- `\label{PR:edge_fraction_show}` (§1.3.4): `counterexample_edge_fraction_show_missing_factor`.
- `\label{TH:disp-lower-bound-show}` (§1.3.3): `counterexample_disp_lower_bound_show_lu_one`.
- §1.3.4 Vertex Expander Corollary (ii): `counterexample_vertex_expander_k_one`.
- `\label{TH:disp_to_conf_lower_bound}` (Appendix A):
  `counterexample_disp_to_conf_missing_eps_edges`.
- `\label{TH:disp_to_conf_random_const}` (Appendix A):
  `counterexample_disp_to_conf_random_const_boundary`.
- `\label{PR:vertex-upper-bound-flip}` (§5.2): `counterexample_vertex_upper_bound_mu_gt`.
- `\label{EQ:rk_m_ineq}`, `\label{RM:limit_of_rand_disp}` (Appendix A):
  `counterexample_rk_m_ineq_direction`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2601_20039/README.md`.
-/

public section

namespace Papers.arxiv_2601_20039

open MeasureTheory ProbabilityTheory
open scoped Finset ENNReal unitInterval

noncomputable section

/-! ### 1. Hypergeometric–binomial lower-bound variance hypothesis -/

/-- Under the population-variance condition `1 ≤ n * p * (1 - p)` (without `1 ≤ k * p * (1 - p)`),
there exist valid parameters `(n, m, k, p)` for which the normalized total variation distance
`distTV (hypergeometricMeasure n m k) (binomial k p)` is strictly smaller than
`(1 / 28) * (k - 1) / (n - 1)`. -/
theorem counterexample_binhyp_lower_bound :
    ∃ (n m k : ℕ) (p : unitInterval),
      1 ≤ k ∧ k ≤ m ∧ m ≤ n ∧ 2 ≤ n ∧
      (p : ℝ) = (m : ℝ) / (n : ℝ) ∧
      1 ≤ (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ∧
      distTV (TauCeti.Probability.hypergeometricMeasure n m k) (ProbabilityTheory.binomial k p) <
        (1 / 28 : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) - 1) := by
  obtain ⟨n, m, k, p, hk1, hkm, hmn, hn2, hp, hpop, hlt⟩ :=
    PaperLib.ProbabilityTheory.exists_hypergeometric_binomial_tv_lt_of_small_variance
  refine ⟨n, m, k, p, hk1, hkm, hmn, hn2, hp, hpop, ?_⟩
  rw [distTV_def, show (1 / 28 : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) - 1) =
    (1 / 2 : ℝ) * ((1 / 14 : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) - 1)) by ring]
  linarith

/-! ### 2. `(D - 1) / |E|` vs `D / |E|` in typical hypergeometric convergence -/

private def singlePairHypergraph : MultiHypergraph (Fin 16000) (Fin 1) where
  verts := Finset.univ
  edges := Finset.univ
  inc _ := {⟨0, by omega⟩, ⟨1, by omega⟩}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

private lemma singlePairHypergraph_isUniform : singlePairHypergraph.IsUniform 2 := by
  intro _ _
  have hne : (⟨0, by omega⟩ : Fin 16000) ≠ ⟨1, by omega⟩ := by decide
  exact Finset.card_pair hne

private lemma singlePairHypergraph_degree_le (v : Fin 16000) :
    singlePairHypergraph.degree v ≤ 1 := by
  rw [MultiHypergraph.degree_def]
  exact (Finset.card_le_card (singlePairHypergraph.incEdges_subset_edges v)).trans_eq
    (Finset.card_fin 1)

private lemma singlePairHypergraph_maxDegree : maxDegree singlePairHypergraph = 1 := by
  refine le_antisymm
    (by rw [maxDegree_def]; exact Finset.sup_le fun v _ ↦ singlePairHypergraph_degree_le v) ?_
  let v0 : Fin 16000 := ⟨0, by omega⟩
  have hv0 : v0 ∈ singlePairHypergraph.verts := Finset.mem_univ v0
  have he0 : (0 : Fin 1) ∈ singlePairHypergraph.incEdges v0 :=
    MultiHypergraph.mem_incEdges_iff.mpr ⟨Finset.mem_univ _, by simp [singlePairHypergraph, v0]⟩
  have hpos : 1 ≤ singlePairHypergraph.degree v0 :=
    singlePairHypergraph.degree_def v0 ▸ Finset.card_pos.mpr ⟨0, he0⟩
  exact hpos.trans (degree_le_maxDegree hv0)

/-- On a `2`-uniform hypergraph with a single edge (`maxDegree H = D = 1`) on `16000` vertices at
`p = 1 / 8`, `m = 2000`, and `ε = 1 / 5`, every `2000`-element vertex subset `A` satisfies
`1 / 5 ≤ distTV (hitsLaw H A) (hypergeometricMeasure #H.verts m 2)` (so the tail event has
probability `1`), whereas the unadjusted bound with `(D - 1) / #H.edges` is strictly `< 1`. -/
theorem counterexample_typical_maxDeg_sub_one :
    ∃ (H : MultiHypergraph (Fin 16000) (Fin 1)),
      H.edges.Nonempty ∧
      H.IsUniform 2 ∧
      maxDegree H = 1 ∧
      (∀ v ∈ H.verts, H.degree v ≤ 1) ∧
      (2000 : ℝ) = (1 / 8 : ℝ) * (#H.verts : ℝ) ∧
      max (4 * (2 : ℝ) ^ 2) (2 * (2 : ℝ) / ((1 / 8 : ℝ) * (1 - 1 / 8))) ≤ (#H.verts : ℝ) ∧
      (ProbabilityTheory.uniformOn
        (H.verts.powersetCard 2000 : Set (Finset (Fin 16000)))).real
          {A | (1 / 5 : ℝ) ≤ distTV (hitsLaw H A)
            (TauCeti.Probability.hypergeometricMeasure #H.verts 2000 2)} = 1 ∧
      (1 / (1 / 5 : ℝ) ^ 2) *
          (distA 2 (1 / 8) / (#H.verts : ℝ) + ((1 - 1 : ℝ) / (#H.edges : ℝ)) * distB 2) < 1 := by
  let H := singlePairHypergraph
  have hV_card : #H.verts = 16000 := Finset.card_fin 16000
  have hE_card : #H.edges = 1 := Finset.card_fin 1
  have hE_ne : H.edges.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hunif : H.IsUniform 2 := singlePairHypergraph_isUniform
  refine ⟨H, hE_ne, hunif, singlePairHypergraph_maxDegree,
    fun v _ ↦ singlePairHypergraph_degree_le v, ?_, ?_, ?_, ?_⟩
  · rw [hV_card]; norm_num
  · rw [hV_card]; norm_num
  · set Z := TauCeti.Probability.hypergeometricMeasure #H.verts 2000 2
    set μ := ProbabilityTheory.uniformOn (H.verts.powersetCard 2000 : Set (Finset (Fin 16000)))
    have hm_le : 2000 ≤ #H.verts := by omega
    have hk_le : 2 ≤ #H.verts := by omega
    have : IsProbabilityMeasure Z :=
      TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hm_le hk_le
    have : IsProbabilityMeasure μ :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn (H.verts.powersetCard 2000).finite_toSet
        (Finset.powersetCard_nonempty.mpr hm_le)
    have hZ_le : ∀ j : ℕ, j ≤ 2 → Z.real {j} ≤ 4 / 5 := by
      intro j hj
      have hc16 : Nat.choose 16000 2 = 127992000 := by norm_num [Nat.choose_two_right]
      have hc14 : Nat.choose 14000 2 = 97993000 := by norm_num [Nat.choose_two_right]
      have hc2 : Nat.choose 2000 2 = 1999000 := by norm_num [Nat.choose_two_right]
      dsimp only [Z]
      rw [hV_card,
        TauCeti.Probability.hypergeometricMeasure_real_singleton (by omega : 2000 ≤ 16000)]
      interval_cases j <;> norm_num [hc16, hc14, hc2]
    have hall : ∀ A : Finset (Fin 16000), (1 / 5 : ℝ) ≤ distTV (hitsLaw H A) Z := by
      intro A
      have : IsProbabilityMeasure (hitsLaw H A) := isProbabilityMeasure_hitsLaw H A hE_ne
      let j0 : ℕ := #(H.inc 0 ∩ A)
      have hj0_le : j0 ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq (hunif 0 (Finset.mem_univ 0))
      have hhit1 : (hitsLaw H A).real {j0} = 1 := by
        rw [hitsLaw_real_singleton, hE_card]
        have heq : edgesWithHits H A j0 = {0} := by
          ext e
          fin_cases e
          simp [H, singlePairHypergraph, j0]
        simp [heq]
      have htv := abs_measureReal_sub_le_distTV (hitsLaw H A) Z {j0}
      have hZ_j0 := hZ_le j0 hj0_le
      have hsub : (1 / 5 : ℝ) ≤ |(hitsLaw H A).real {j0} - Z.real {j0}| := by
        rw [hhit1]
        exact (by linarith : (1 / 5 : ℝ) ≤ 1 - Z.real {j0}).trans (le_abs_self _)
      exact hsub.trans htv
    have hset : {A : Finset (Fin 16000) | (1 / 5 : ℝ) ≤ distTV (hitsLaw H A) Z} = Set.univ :=
      Set.eq_univ_of_forall hall
    rw [hset, probReal_univ]
  · rw [hV_card, hE_card, distA_def]
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith

/-! ### 3. `|V|` vs `|E| / D` threshold in typical disjointness -/

private def disjointMatching {N M : ℕ} (hNM : 2 * M ≤ N) :
    MultiHypergraph (Fin N) (Fin M) where
  verts := Finset.univ
  edges := Finset.univ
  inc e := {⟨2 * e.1, by omega⟩, ⟨2 * e.1 + 1, by omega⟩}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

private lemma disjointMatching_isUniform {N M : ℕ} (hNM : 2 * M ≤ N) :
    (disjointMatching hNM).IsUniform 2 := by
  intro e _
  have hne : (⟨2 * e.1, by omega⟩ : Fin N) ≠ ⟨2 * e.1 + 1, by omega⟩ := by
    intro h
    simp only [Fin.mk.injEq] at h
    omega
  exact Finset.card_pair hne

private lemma disjointMatching_degree_le {N M : ℕ} (hNM : 2 * M ≤ N) (v : Fin N) :
    (disjointMatching hNM).degree v ≤ 1 := by
  rw [MultiHypergraph.degree_def]
  refine Finset.card_le_one.mpr fun e1 he1 e2 he2 ↦ ?_
  rw [MultiHypergraph.mem_incEdges_iff] at he1 he2
  have hv1 : v.1 = 2 * e1.1 ∨ v.1 = 2 * e1.1 + 1 := by
    simpa [disjointMatching, Fin.ext_iff] using he1.2
  have hv2 : v.1 = 2 * e2.1 ∨ v.1 = 2 * e2.1 + 1 := by
    simpa [disjointMatching, Fin.ext_iff] using he2.2
  ext
  omega

private lemma rpow_neg_quarter_lt {x c : ℝ} (hc : 0 < c) (hx : c ^ 4 < x) :
    x ^ (-(1 / 4 : ℝ)) < 1 / c := by
  have hx_pos : 0 < x := lt_trans (pow_pos hc 4) hx
  have hrp : c < x ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_lt_rpow (pow_nonneg hc.le 4) hx (by norm_num : (0 : ℝ) < 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hc.le,
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  rw [Real.rpow_neg hx_pos.le, one_div c]
  exact inv_strictAnti₀ hc hrp

private lemma rpow_neg_half_le {x c : ℝ} (hc : 0 < c) (hx : c ^ 2 ≤ x) :
    x ^ (-(1 / 2 : ℝ)) ≤ 1 / c := by
  have hx_pos : 0 < x := lt_of_lt_of_le (pow_pos hc 2) hx
  have hrp : c ≤ x ^ (1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg hc.le 2) hx (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hc.le,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
  rw [Real.rpow_neg hx_pos.le, one_div c]
  exact inv_anti₀ hc hrp

private lemma cor_thm0_rhs_lt_one {x : ℝ} (hx : (90001 : ℝ) ≤ x) :
    (4 * corThm0Const) / (Real.exp 2 * (1 / 2 : ℝ) * (Real.log (1 - (1 / 2 : ℝ))) ^ 2) *
      (x / (1 : ℝ)) ^ (-(1 / 2 : ℝ)) < 1 := by
  rw [corThm0Const_def, div_one]
  have hexp2 : (7 : ℝ) ≤ Real.exp 2 := by
    have h1 : (271 / 100 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (7 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
    rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num] at hsq
  have hlog2 : (69 / 100 : ℝ) ≤ -Real.log (1 - (1 / 2 : ℝ)) := by
    have hneg : -Real.log (1 - (1 / 2 : ℝ)) = Real.log 2 := by
      rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv, neg_neg]
    linarith [Real.log_two_gt_d9]
  have hlog_sq : (9 / 20 : ℝ) ≤ (Real.log (1 - (1 / 2 : ℝ))) ^ 2 := by nlinarith
  have hdenom : (63 / 40 : ℝ) ≤ Real.exp 2 * (1 / 2 : ℝ) * (Real.log (1 - (1 / 2 : ℝ))) ^ 2 := by
    nlinarith
  have hfrac_le :
      (4 * (114 : ℝ)) / (Real.exp 2 * (1 / 2 : ℝ) * (Real.log (1 - (1 / 2 : ℝ))) ^ 2) ≤ 290 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hrpow_le : x ^ (-(1 / 2 : ℝ)) ≤ 1 / 300 :=
    rpow_neg_half_le (by norm_num) (by linarith : (300 : ℝ) ^ 2 ≤ x)
  have hrpow_nn : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hprod := mul_le_mul hfrac_le hrpow_le hrpow_nn (by norm_num)
  linarith

private lemma disjointMatching_threshold_witness {N m M : ℕ}
    (hM_pos : 0 < M) (hM_mod : M % 4 = 1) (hNM : 2 * M ≤ N) (hm : N = 2 * m)
    (hn_ge : 16 ≤ (N : ℝ)) (hpow : (4 * (M : ℝ)) ^ 4 < (N : ℝ)) (hM_ge : (90001 : ℝ) ≤ (M : ℝ)) :
    ∃ (H : MultiHypergraph (Fin N) (Fin M)),
      H.edges.Nonempty ∧
      H.IsUniform 2 ∧
      (∀ v ∈ H.verts, H.degree v ≤ 1) ∧
      (m : ℝ) = (1 / 2 : ℝ) * (#H.verts : ℝ) ∧
      max (4 * (2 : ℝ) ^ 2) (2 * (2 : ℝ) / ((1 / 2 : ℝ) * (1 - 1 / 2))) ≤ (#H.verts : ℝ) ∧
      (ProbabilityTheory.uniformOn
        (H.verts.powersetCard m : Set (Finset (Fin N)))).real
          {A | (#H.verts : ℝ) ^ (-(1 - (1 / 2 : ℝ)) / 2) ≤
            |(hitsLaw H A).real {0} - (1 - (1 / 2 : ℝ)) ^ 2|} = 1 ∧
      (4 * corThm0Const) / (Real.exp 2 * (1 / 2 : ℝ) * (Real.log (1 - (1 / 2 : ℝ))) ^ 2) *
          ((#H.edges : ℝ) / (1 : ℝ)) ^ (-(1 / 2 : ℝ)) < 1 := by
  let H := disjointMatching hNM
  have hV_card : #H.verts = N := Finset.card_fin N
  have hE_card : #H.edges = M := Finset.card_fin M
  have hE_ne : H.edges.Nonempty := ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
  refine ⟨H, hE_ne, disjointMatching_isUniform hNM, fun v _ ↦ disjointMatching_degree_le hNM v,
    ?_, ?_, ?_, ?_⟩
  · rw [hV_card, hm]; push_cast; ring
  · rw [hV_card]
    have hmax : max (4 * (2 : ℝ) ^ 2) (2 * (2 : ℝ) / ((1 / 2 : ℝ) * (1 - 1 / 2))) = 16 := by
      norm_num
    linarith
  · set μ := ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset (Fin N)))
    have hm_le : m ≤ #H.verts := by omega
    have : IsProbabilityMeasure μ :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn (H.verts.powersetCard m).finite_toSet
        (Finset.powersetCard_nonempty.mpr hm_le)
    have h4M_pos : (0 : ℝ) < 4 * (M : ℝ) := by positivity
    have hthresh_lt :
        (#H.verts : ℝ) ^ (-(1 - (1 / 2 : ℝ)) / 2) < 1 / (4 * (M : ℝ)) := by
      rw [hV_card, show -(1 - (1 / 2 : ℝ)) / 2 = -(1 / 4 : ℝ) by norm_num]
      exact rpow_neg_quarter_lt h4M_pos hpow
    have hall :
        ∀ A : Finset (Fin N),
          (#H.verts : ℝ) ^ (-(1 - (1 / 2 : ℝ)) / 2) ≤
            |(hitsLaw H A).real {0} - (1 - (1 / 2 : ℝ)) ^ 2| := by
      intro A
      rw [hitsLaw_real_singleton, hE_card]
      let q : ℕ := #(edgesWithHits H A 0)
      have hne_int : 4 * (q : ℤ) - (M : ℤ) ≠ 0 := by omega
      have habs_int : (1 : ℤ) ≤ |4 * (q : ℤ) - (M : ℤ)| := Int.one_le_abs hne_int
      have habs_real : (1 : ℝ) ≤ |4 * (q : ℝ) - (M : ℝ)| := by exact_mod_cast habs_int
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      have hrew :
          |(q : ℝ) / (M : ℝ) - (1 - (1 / 2 : ℝ)) ^ 2| =
            |4 * (q : ℝ) - (M : ℝ)| / (4 * (M : ℝ)) := by
        have : (q : ℝ) / (M : ℝ) - (1 - (1 / 2 : ℝ)) ^ 2 =
            (4 * (q : ℝ) - (M : ℝ)) / (4 * (M : ℝ)) := by field_simp [hM_ne]; ring
        rw [this, abs_div, abs_of_pos h4M_pos]
      have hge : 1 / (4 * (M : ℝ)) ≤ |(q : ℝ) / (M : ℝ) - (1 - (1 / 2 : ℝ)) ^ 2| := by
        rw [hrew]
        exact div_le_div_of_nonneg_right habs_real h4M_pos.le
      exact hthresh_lt.le.trans hge
    have hset :
        {A : Finset (Fin N) |
          (#H.verts : ℝ) ^ (-(1 - (1 / 2 : ℝ)) / 2) ≤
            |(hitsLaw H A).real {0} - (1 - (1 / 2 : ℝ)) ^ 2|} = Set.univ :=
      Set.eq_univ_of_forall hall
    rw [hset, probReal_univ]
  · rw [hE_card]
    exact cor_thm0_rhs_lt_one hM_ge

/-- On a `2`-uniform matching of `90001` disjoint edges on `2 * 10 ^ 23` vertices (`D = 1`,
`p = 1 / 2`, `m = 10 ^ 23`, `α = 1 / 2`), replacing the effective-size threshold
`(#H.edges / D) ^ (-(1 - α) / 2)` in `typical_disjoint_prob_bound` by `(#H.verts) ^ (-(1 - α) / 2)`
gives an event of probability `1`, whereas the upper bound in terms of `nEff = #H.edges / D` is
strictly `< 1`. -/
theorem counterexample_cor_thm0_threshold :
    ∃ (H : MultiHypergraph (Fin (2 * 10 ^ 23)) (Fin 90001)),
      H.edges.Nonempty ∧
      H.IsUniform 2 ∧
      (∀ v ∈ H.verts, H.degree v ≤ 1) ∧
      ((10 ^ 23 : ℕ) : ℝ) = (1 / 2 : ℝ) * (#H.verts : ℝ) ∧
      max (4 * (2 : ℝ) ^ 2) (2 * (2 : ℝ) / ((1 / 2 : ℝ) * (1 - 1 / 2))) ≤ (#H.verts : ℝ) ∧
      (ProbabilityTheory.uniformOn
        (H.verts.powersetCard (10 ^ 23) : Set (Finset (Fin (2 * 10 ^ 23))))).real
          {A | (#H.verts : ℝ) ^ (-(1 - (1 / 2 : ℝ)) / 2) ≤
            |(hitsLaw H A).real {0} - (1 - (1 / 2 : ℝ)) ^ 2|} = 1 ∧
      (4 * corThm0Const) / (Real.exp 2 * (1 / 2 : ℝ) * (Real.log (1 - (1 / 2 : ℝ))) ^ 2) *
          ((#H.edges : ℝ) / (1 : ℝ)) ^ (-(1 / 2 : ℝ)) < 1 :=
  disjointMatching_threshold_witness (N := 2 * 10 ^ 23) (m := 10 ^ 23) (M := 90001)
    (by norm_num) (by norm_num) (by norm_num) rfl
    (by push_cast; norm_num) (by push_cast; norm_num) (by norm_num)

/-! ### 4. Binomial-coefficient typo in worst-case uniform confiner lower bound -/

private def completeTwoGraph10 : MultiHypergraph (Fin 10) (Finset (Fin 10)) where
  verts := Finset.univ
  edges := (Finset.univ : Finset (Fin 10)).powersetCard 2
  inc e := if e ∈ (Finset.univ : Finset (Fin 10)).powersetCard 2 then e else ∅
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ he := ite_eq_right he

/-- On the complete `2`-uniform hypergraph on `10` vertices at `p = 1 / 2` (`m = 5`), `H` is a
`(2 / 9, 1 / 2)`-confiner (`confinementProb H A = 5.choose 2 / 10.choose 2 = 2 / 9`), whereas the
printed expression `((#H.verts).choose 2)⁻¹ * (#H.verts - 2).choose (⌊p * #H.verts⌋ - 2)` equals
`56 / 45 > 1 > 2 / 9`. -/
theorem counterexample_uniform_confiner_binomial_typo :
    ∃ (H : MultiHypergraph (Fin 10) (Finset (Fin 10))),
      H.verts.Nonempty ∧
      H.edges.Nonempty ∧
      H.IsUniform 2 ∧
      #H.verts = 10 ∧
      IsConfiner H (2 / 9) (1 / 2) ∧
      (1 : ℝ) <
        (((#H.verts).choose 2 : ℝ))⁻¹ *
          (((#H.verts - 2).choose (Nat.floor ((1 / 2 : ℝ) * (#H.verts : ℝ)) - 2) : ℝ)) := by
  let H := completeTwoGraph10
  have hV_card : #H.verts = 10 := Finset.card_fin 10
  have hE_card : #H.edges = 45 := by
    change #((Finset.univ : Finset (Fin 10)).powersetCard 2) = 45
    rw [Finset.card_powersetCard, Finset.card_fin]
    norm_num [Nat.choose_two_right]
  have hV_ne : H.verts.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hE_ne : H.edges.Nonempty := Finset.card_pos.mp (by omega)
  have hunif : H.IsUniform 2 := by
    intro e he
    dsimp only [H, completeTwoGraph10] at he ⊢
    rw [ite_eq_left he]
    exact (Finset.mem_powersetCard.mp he).2
  have hfl : Nat.floor ((1 / 2 : ℝ) * ((10 : ℕ) : ℝ)) = 5 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  refine ⟨H, hV_ne, hE_ne, hunif, hV_card, ?_, ?_⟩
  · intro A _ hAcard
    rw [hV_card, hfl] at hAcard
    have hconf_eq : confinedEdges H A = A.powersetCard 2 := by
      ext e
      simp only [mem_confinedEdges, H, completeTwoGraph10, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hc, hsub⟩
        rw [ite_eq_left hc] at hsub
        exact ⟨hsub, hc⟩
      · rintro ⟨hsub, hc⟩
        rw [ite_eq_left hc]
        exact ⟨hc, hsub⟩
    rw [confinementProb_def, hconf_eq, Finset.card_powersetCard, hAcard, hE_card]
    norm_num [Nat.choose_two_right]
  · rw [hV_card, hfl]
    have hc10 : Nat.choose 10 2 = 45 := by norm_num [Nat.choose_two_right]
    have hc83 : Nat.choose 8 3 = 56 := by decide
    norm_num [hc10, hc83]

/-! ### 5. Direction of monotonicity in `r` and `k = 1` degeneracy of `f_{k,r}` -/

/-- Counterexamples for the `f_{k,r}` derivative and `r`-monotonicity boundary conditions:
(1) for `k = 1`, `f_kr 1 r x = x` is independent of `r > 0` on `[0, 1]`;
(2) whenever `k ≠ 0` and `r * k = 1`, `deriv (f_kr k r) x = 1 / (r * k)` (equality holds in the
lower derivative bound); and
(3) for `k = 2 > 1`, `1 / 2 ≤ 1 < 2`, and `x = 1 / 2 ∈ (0, 1)`,
`f_kr 2 2 (1 / 2) < f_kr 2 1 (1 / 2)` (strictly decreasing in `r`, opposite to
`f_{k,r}(x) < f_{k,r'}(x)`). -/
theorem counterexample_f_kr_decrease_sign_and_k_one :
    (∀ r x : ℝ, 0 < r → x ∈ Set.Icc (0 : ℝ) 1 → f_kr 1 r x = x) ∧
    (∀ k r x : ℝ, k ≠ 0 → r * k = 1 → deriv (f_kr k r) x = 1 / (r * k)) ∧
    f_kr 2 2 (1 / 2) < f_kr 2 1 (1 / 2) := by
  refine ⟨fun r x hr hx ↦ f_kr_one_k hr hx, ?_, ?_⟩
  · intro k r x hk hrk
    have hfun : f_kr k r = id := funext fun y ↦ f_kr_eq_self_of_mul_eq_one hk hrk
    rw [hfun, deriv_id', hrk, div_one]
  · exact f_kr_strictAnti_in_r (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩

/-! ### 6. Zero-weight support condition in `hard_optimization` -/

/-- When a probability weight vanishes (`u = ![1, 0]`, `x = ![3, 4]`, `k = 2`, `d = 3`,
`r = 3 / 2`, `δ = 1 / 2`, `γ = 1 - (1 / 2) ^ (1 / 3)`), all hypotheses of `hard_optimization` hold
and `optF u x r γ = f_kr k r δ` attains equality even though `x 0 ≠ x 1`. -/
theorem counterexample_hard_optimization_zero_weight :
    ∃ (u x : Fin 2 → ℝ) (k d r δ γ : ℝ),
      (∀ i, 0 ≤ u i) ∧
      (∑ i, u i = 1) ∧
      0 < k ∧
      (∀ i, 3 ≤ x i) ∧
      d = ∑ i, x i * u i ∧
      r = d / k ∧
      γ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∑ i, u i * (1 - (1 - γ) ^ (x i)) = δ) ∧
      optF u x r γ = f_kr k r δ ∧
      x 0 ≠ x 1 := by
  let u : Fin 2 → ℝ := ![1, 0]
  let x : Fin 2 → ℝ := ![3, 4]
  let γ : ℝ := 1 - (1 / 2 : ℝ) ^ (1 / 3 : ℝ)
  have hu_nn : ∀ i : Fin 2, 0 ≤ u i := Fin.forall_fin_two.mpr ⟨by norm_num [u], by norm_num [u]⟩
  have hu_sum : ∑ i : Fin 2, u i = 1 := by simp [Fin.sum_univ_two, u]
  have hx_ge : ∀ i : Fin 2, 3 ≤ x i := Fin.forall_fin_two.mpr ⟨by norm_num [x], by norm_num [x]⟩
  have hd_eq : (3 : ℝ) = ∑ i : Fin 2, x i * u i := by simp [Fin.sum_univ_two, u, x]
  have hrp_pos : 0 < (1 / 2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hrp_lt : (1 / 2 : ℝ) ^ (1 / 3 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [γ]; linarith, by dsimp only [γ]; linarith⟩
  have hγ_sum : ∑ i : Fin 2, u i * (1 - (1 - γ) ^ (x i)) = 1 / 2 := by
    simp only [Fin.sum_univ_two, u, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero]
    have h1γ : 1 - γ = (1 / 2 : ℝ) ^ (1 / 3 : ℝ) := by dsimp only [γ]; ring
    rw [h1γ, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / 3 : ℝ) * 3 = 1 by norm_num, Real.rpow_one]
    norm_num
  have heq : optF u x (3 / 2) γ = f_kr 2 (3 / 2) (1 / 2) :=
    (hard_optimization hu_nn hu_sum (by norm_num) hx_ge hd_eq (by norm_num) hγ_mem hγ_sum).2.mpr
      (Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun h0 ↦ absurd h0 (by norm_num [u])⟩)
  exact ⟨u, x, 2, 3, 3 / 2, 1 / 2, γ, hu_nn, hu_sum, by norm_num, hx_ge, hd_eq, by norm_num,
    hγ_mem, hγ_sum, heq, by norm_num [x]⟩

/-! ### 7. Missing `(1 - γ)` factor in regular confined-edge showcase bound -/

private def fourCycleHypergraph : MultiHypergraph (Fin 4) (Fin 4) where
  verts := Finset.univ
  edges := Finset.univ
  inc e := {e, e + 1}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- On the `2`-regular `2`-uniform `4`-cycle on `Fin 4` (`sparsity H = 1`, `#(H.inc e) * (2 - 1) =
2 < 4 = #H.edges`) at `γ = 3 / 4`, the expected confined-edge fraction is at most `1`, whereas
omitting `(1 - γ)` from `γ + (1 - γ) * (1 - (1 - γ) ^ (d - 1)) ^ (d / sparsity H)` yields
`21 / 16 > 1`. -/
theorem counterexample_edge_fraction_show_missing_factor :
    ∃ (H : MultiHypergraph (Fin 4) (Fin 4)),
      H.verts.Nonempty ∧
      H.edges.Nonempty ∧
      H.IsRegular 2 ∧
      H.IsUniform 2 ∧
      (∀ e ∈ H.edges, #(H.inc e) * (2 - 1) < #H.edges) ∧
      bernoulliExpectation H.edges (3 / 4)
          (fun B ↦ (#(confinedEdges H (coveredVerts H B)) : ℝ) / (#H.edges : ℝ)) ≤ 1 ∧
      (1 : ℝ) <
        (3 / 4 : ℝ) + (1 - (1 - (3 / 4 : ℝ)) ^ (2 - 1 : ℕ)) ^ ((2 : ℝ) / sparsity H) := by
  let H := fourCycleHypergraph
  have hV_ne : H.verts.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hE_ne : H.edges.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hunif : H.IsUniform 2 := by
    intro e _
    change #({e, e + 1} : Finset (Fin 4)) = 2
    fin_cases e <;> decide
  have hreg : H.IsRegular 2 := by
    intro v _
    have heq : H.incEdges v = {v - 1, v} := by
      ext e
      rw [MultiHypergraph.mem_incEdges_iff]
      change e ∈ Finset.univ ∧ v ∈ ({e, e + 1} : Finset (Fin 4)) ↔ e ∈ ({v - 1, v} : Finset (Fin 4))
      fin_cases v <;> fin_cases e <;> decide
    rw [MultiHypergraph.degree_def, heq]
    fin_cases v <;> decide
  have hsum : ∀ e ∈ H.edges, #(H.inc e) * (2 - 1) < #H.edges := by
    intro e he
    rw [hunif e he]
    change 2 * (2 - 1) < #(Finset.univ : Finset (Fin 4))
    decide
  have hexp_le :
      bernoulliExpectation H.edges (3 / 4)
          (fun B ↦ (#(confinedEdges H (coveredVerts H B)) : ℝ) / (#H.edges : ℝ)) ≤ 1 := by
    rw [bernoulliExpectation_def]
    calc
      ∑ B ∈ H.edges.powerset,
          bernoulliWeight H.edges (3 / 4) B *
            ((#(confinedEdges H (coveredVerts H B)) : ℝ) / (#H.edges : ℝ))
          ≤ ∑ B ∈ H.edges.powerset, bernoulliWeight H.edges (3 / 4) B * 1 := by
            refine Finset.sum_le_sum fun B _ ↦ mul_le_mul_of_nonneg_left ?_
              (bernoulliWeight_nonneg ⟨by norm_num, by norm_num⟩)
            rw [← confinementProb_def]
            exact confinementProb_le_one H (coveredVerts H B)
      _ = 1 := by simpa using sum_bernoulliWeight_eq_one H.edges (3 / 4)
  have hsp : sparsity H = 1 := by
    rw [sparsity_def]
    change (#(Finset.univ : Finset (Fin 4)) : ℝ) / (#(Finset.univ : Finset (Fin 4)) : ℝ) = 1
    norm_num
  refine ⟨H, hV_ne, hE_ne, hreg, hunif, hsum, hexp_le, ?_⟩
  rw [hsp]
  norm_num

/-! ### 8. `L * U = 1` (`m = n + d`) boundary in Boolean functional disperser seed bound -/

/-- For `u = 1` (`U = 2 ^ u = 2`), fixed seed length `d = 1`, and any `n ≥ 1` with `m = n + 1`
(`ℓ = n - m = -1`, `L = 2 ^ ℓ = 1 / 2`, `L * U = 1`, `(1 - 1 / U) ^ (L * U) = 1 / 2`), appending
the single seed bit defines an injective map `F : (Fin n → Bool) × (Fin 1 → Bool) → (Fin (n + 1) →
Bool)` that is a `(n - 1, 1 / 2 + ε̃)`-disperser for every `ε̃ ≥ 0`; hence for every constant `C`
and threshold `N₀`, there exist `n ≥ N₀` and `ε̃ ∈ (0, 1 / 2)` where `d = 1 < -log₂ ε̃ - C`. -/
theorem counterexample_disp_lower_bound_show_lu_one :
    (∀ n : ℕ, 1 ≤ n →
      ∃ F : (Fin n → Bool) × (Fin 1 → Bool) → (Fin (n + 1) → Bool),
        ∀ ε_tilde : ℝ, 0 ≤ ε_tilde → IsFuncDisperser F (n - 1) (1 / 2 + ε_tilde)) ∧
    (∀ (C : ℝ) (N₀ : ℕ),
      ∃ (n : ℕ) (ε_tilde : ℝ) (F : (Fin n → Bool) × (Fin 1 → Bool) → (Fin (n + 1) → Bool)),
        max 1 N₀ ≤ n ∧
        ε_tilde ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
        IsFuncDisperser F (n - 1) (1 / 2 + ε_tilde) ∧
        (1 : ℝ) < -Real.log ε_tilde / Real.log 2 - C) := by
  have hconstruct :
      ∀ n : ℕ, 1 ≤ n →
        ∃ F : (Fin n → Bool) × (Fin 1 → Bool) → (Fin (n + 1) → Bool),
          ∀ ε_tilde : ℝ, 0 ≤ ε_tilde → IsFuncDisperser F (n - 1) (1 / 2 + ε_tilde) := by
    intro n hn
    let F : (Fin n → Bool) × (Fin 1 → Bool) → (Fin (n + 1) → Bool) :=
      fun p ↦ Fin.snoc p.1 (p.2 0)
    have hF_inj : Function.Injective F := by
      intro p q hpq
      ext i
      · have h := congrFun hpq (Fin.castSucc i)
        simpa [F] using h
      · fin_cases i
        have h := congrFun hpq (Fin.last n)
        simpa [F] using h
    refine ⟨F, fun ε_tilde hε A hA ↦ ?_⟩
    have huniv_card : #(Finset.univ : Finset (Fin 1 → Bool)) = 2 := by decide
    have himg : #((A ×ˢ (Finset.univ : Finset (Fin 1 → Bool))).image F) = 2 ^ n := by
      rw [Finset.card_image_of_injective _ hF_inj, Finset.card_product, hA, huniv_card,
        ← pow_succ, show n - 1 + 1 = n by omega]
    rw [himg]
    push_cast
    have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
    have h2n : 0 ≤ (2 : ℝ) ^ n := by positivity
    rw [hpow]
    nlinarith
  refine ⟨hconstruct, fun C N₀ ↦ ?_⟩
  let n : ℕ := max 1 N₀
  have hn1 : 1 ≤ n := le_max_left 1 N₀
  obtain ⟨F, hF⟩ := hconstruct n hn1
  let r : ℕ := max 2 (Nat.ceil (C + 2))
  have hr2 : 2 ≤ r := le_max_left 2 _
  have hrC : C + 2 ≤ (r : ℝ) :=
    (Nat.le_ceil (C + 2)).trans (Nat.cast_le.mpr (le_max_right 2 _))
  let ε_tilde : ℝ := (1 / 2 : ℝ) ^ r
  have hε_pos : 0 < ε_tilde := by dsimp only [ε_tilde]; positivity
  have hε_lt : ε_tilde < 1 / 2 := by
    dsimp only [ε_tilde]
    calc
      (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hr2
      _ < 1 / 2 := by norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_eq : -Real.log ε_tilde / Real.log 2 = (r : ℝ) := by
    dsimp only [ε_tilde]
    rw [Real.log_pow, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    field_simp [hlog2_pos.ne']
  exact ⟨n, ε_tilde, F, le_rfl, ⟨hε_pos, hε_lt⟩, hF ε_tilde hε_pos.le, by linarith⟩

/-! ### 9. `k = 1` degeneracy in vertex-expander error bound -/

private def singletonHypergraph (n : ℕ) : MultiHypergraph (Fin n) (Fin n) where
  verts := Finset.univ
  edges := Finset.univ
  inc e := {e}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- For `k = 1`, every `n ≥ 1`, and every `δ ∈ (0, 1)`, the `1`-uniform hypergraph of singleton
edges on `Fin n` has `sparsity H = 1` and `avgUniformity H = 1`, and at `ε = δ` every subset
`A ⊆ H.verts` of size `⌈δ * #H.verts⌉` meets at least `⌈ε * sparsity H * #H.verts⌉` edges, while
`1 - (1 - δ) ^ 1 - c * δ ^ 2 * (1 - δ) / (sparsity H * 1) < ε` for every positive constant `c`. -/
theorem counterexample_vertex_expander_k_one :
    ∀ (n : ℕ), 1 ≤ n → ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (H : MultiHypergraph (Fin n) (Fin n)),
        H.verts.Nonempty ∧
        H.edges.Nonempty ∧
        H.IsUniform 1 ∧
        #H.verts = n ∧
        sparsity H = 1 ∧
        avgUniformity H = 1 ∧
        (∀ A ⊆ H.verts, #A = Nat.ceil (δ * (#H.verts : ℝ)) →
          Nat.ceil (δ * sparsity H * (#H.verts : ℝ)) ≤
            #(H.edges.filter (fun e ↦ (H.inc e ∩ A).Nonempty))) ∧
        (∀ c : ℝ, 0 < c →
          1 - (1 - δ) ^ (1 : ℕ) - c * δ ^ 2 * (1 - δ) / (sparsity H * 1) < δ) := by
  intro n hn δ hδ
  let H := singletonHypergraph n
  have h0 : 0 < n := by omega
  have hV_card : #H.verts = n := Finset.card_fin n
  have hE_card : #H.edges = n := Finset.card_fin n
  have hV_ne : H.verts.Nonempty := ⟨⟨0, h0⟩, Finset.mem_univ _⟩
  have hE_ne : H.edges.Nonempty := ⟨⟨0, h0⟩, Finset.mem_univ _⟩
  have hunif : H.IsUniform 1 := fun _ _ ↦ Finset.card_singleton _
  have hsp : sparsity H = 1 := by
    rw [sparsity_def, hV_card, hE_card, div_self (Nat.cast_ne_zero.mpr h0.ne')]
  have havg : avgUniformity H = 1 := by
    simpa using avgUniformity_of_isUniform hE_ne hunif
  refine ⟨H, hV_ne, hE_ne, hunif, hV_card, hsp, havg, ?_, ?_⟩
  · intro A _ hA
    rw [hsp, mul_one]
    have hfilt : H.edges.filter (fun e ↦ (H.inc e ∩ A).Nonempty) = A := by
      ext e
      simp only [Finset.mem_filter, H, singletonHypergraph, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx⟩ ↦ by
          rcases Finset.mem_inter.mp hx with ⟨hxe, hxA⟩
          rwa [Finset.mem_singleton.mp hxe] at hxA,
        fun he ↦ ⟨e, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self e, he⟩⟩⟩
    rw [hfilt, hA]
  · intro c hc
    rw [hsp, mul_one, div_one, pow_one]
    have hpos : 0 < c * δ ^ 2 * (1 - δ) :=
      mul_pos (mul_pos hc (sq_pos_of_pos hδ.1)) (sub_pos.mpr hδ.2)
    linarith

/-! ### 10. Necessity of `1 ≤ ε * #H.edges` in disperser-to-confiner sparsity bound -/

private def twoTriplesHypergraph : MultiHypergraph (Fin 12) (Fin 2) where
  verts := Finset.univ
  edges := Finset.univ
  inc i := if i = 0 then {0, 1, 2} else {3, 4, 5}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

/-- On `Fin 12` with two disjoint `3`-edges (`sparsity H = 1 / 6`, `avgUniformity H = 3`) at
`p = 1 / 10` (`max (4 * 3) (2 / (1 - 1 / 10)) = 12 ≤ #H.verts` and `⌊p * #H.verts⌋ = 1`), every
`1`-element subset confines `0` edges, so `IsConfiner H ε (1 / 10)` holds for every `ε ≥ 0`; thus
for every constant `c > 0`, there exists `ε ∈ (0, 1 / 2)` where `IsConfiner H ε (1 / 10)` holds
while `sparsity H < c * (avgUniformity H)⁻¹ * ε⁻¹ * Real.log ((1 - 1 / 10)⁻¹)`. -/
theorem counterexample_disp_to_conf_missing_eps_edges :
    ∃ (H : MultiHypergraph (Fin 12) (Fin 2)),
      H.verts.Nonempty ∧
      H.edges.Nonempty ∧
      H.IsUniform 3 ∧
      sparsity H = 1 / 6 ∧
      avgUniformity H = 3 ∧
      max (4 * avgUniformity H) (2 / (1 - (1 / 10 : ℝ))) ≤ (#H.verts : ℝ) ∧
      (∀ ε : ℝ, 0 ≤ ε → IsConfiner H ε (1 / 10)) ∧
      (∀ c : ℝ, 0 < c →
        ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
          IsConfiner H ε (1 / 10) ∧
          sparsity H <
            c * (avgUniformity H)⁻¹ * ε⁻¹ * Real.log ((1 - (1 / 10 : ℝ))⁻¹)) := by
  let H := twoTriplesHypergraph
  have hV_card : #H.verts = 12 := Finset.card_fin 12
  have hE_card : #H.edges = 2 := Finset.card_fin 2
  have hV_ne : H.verts.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hE_ne : H.edges.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hunif : H.IsUniform 3 := by
    intro e _
    change #(if e = (0 : Fin 2) then ({0, 1, 2} : Finset (Fin 12)) else {3, 4, 5}) = 3
    fin_cases e <;> decide
  have hsp : sparsity H = 1 / 6 := by rw [sparsity_def, hE_card, hV_card]; norm_num
  have havg : avgUniformity H = 3 := by
    simpa using avgUniformity_of_isUniform hE_ne hunif
  have hconf : ∀ ε : ℝ, 0 ≤ ε → IsConfiner H ε (1 / 10) := by
    intro ε hε A _ hAcard
    have hfl : Nat.floor ((1 / 10 : ℝ) * ((12 : ℕ) : ℝ)) = 1 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    rw [hV_card, hfl] at hAcard
    have hemp : confinedEdges H A = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
      rw [mem_confinedEdges] at he
      have hcard := (hunif e he.1).symm.trans_le (Finset.card_le_card he.2)
      omega
    rw [confinementProb_def, hemp]
    simp [hε]
  refine ⟨H, hV_ne, hE_ne, hunif, hsp, havg, ?_, hconf, ?_⟩
  · rw [havg, hV_card]; norm_num
  · intro c hc
    have hlog_pos : 0 < Real.log ((1 - (1 / 10 : ℝ))⁻¹) :=
      Real.log_pos (by norm_num)
    let L : ℝ := c * (3 : ℝ)⁻¹ * Real.log ((1 - (1 / 10 : ℝ))⁻¹)
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    let ε : ℝ := min (1 / 4) L
    have hε_pos : 0 < ε := lt_min (by norm_num) hL_pos
    have hε_lt : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have hε_le_L : ε ≤ L := min_le_right _ _
    have h1_le : 1 ≤ L * ε⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hε_pos]
      exact hε_le_L
    refine ⟨ε, ⟨hε_pos, hε_lt⟩, hconf ε hε_pos.le, ?_⟩
    rw [hsp, havg]
    have hrew :
        c * (3 : ℝ)⁻¹ * ε⁻¹ * Real.log ((1 - (1 / 10 : ℝ))⁻¹) = L * ε⁻¹ := by
      dsimp only [L]; ring
    rw [hrew]
    linarith

/-! ### 11. Strict boundary `exp (-(1 - p) * k + 1) < ε` in random-constant bound -/

/-- For every `p ∈ (0, 1)` and `k : ℝ`:
(1) at the boundary `ε = Real.exp (-(1 - p) * k + 1)`, the denominator
`k - (1 - p)⁻¹ * (Real.log (ε⁻¹) + 1)` vanishes identically; and
(2) for any `ε > 0`, `0 < k - (1 - p)⁻¹ * (Real.log (ε⁻¹) + 1)` holds if and only if the strict
inequality `Real.exp (-(1 - p) * k + 1) < ε` holds. -/
theorem counterexample_disp_to_conf_random_const_boundary {p k : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (let ε := Real.exp (-(1 - p) * k + 1);
      k - (1 - p)⁻¹ * (Real.log (ε⁻¹) + 1) = 0) ∧
    (∀ ε : ℝ, 0 < ε →
      (0 < k - (1 - p)⁻¹ * (Real.log (ε⁻¹) + 1) ↔ Real.exp (-(1 - p) * k + 1) < ε)) := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · dsimp only
    rw [← Real.exp_neg, Real.log_exp]
    field_simp [h1p_pos.ne']
    ring
  · rw [Real.log_inv, sub_pos, inv_mul_lt_iff₀ h1p_pos]
    constructor
    · intro h
      have hexp := Real.exp_lt_exp.mpr (by linarith : -(1 - p) * k + 1 < Real.log ε)
      rwa [Real.exp_log hε] at hexp
    · intro h
      have hlog := Real.log_lt_log (Real.exp_pos _) h
      rw [Real.log_exp] at hlog
      linarith

/-! ### 12. Missing `μ ≤ 1 - β - 2 * η` hypothesis in Bernoulli vertex upper bound -/

private def blockHypergraph (N M s E_tot : ℕ) : MultiHypergraph (Fin N) (Fin E_tot) where
  verts := Finset.univ
  edges := Finset.univ
  inc e := if e.1 < M then Finset.univ.filter (fun v : Fin N ↦ v.1 / s = e.1) else ∅
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (Finset.mem_univ _))

private def blockActiveEdges (M E_tot : ℕ) : Finset (Fin E_tot) :=
  Finset.univ.filter (fun e : Fin E_tot ↦ e.1 < M)

private lemma card_inc_blockHypergraph_of_lt {N M s E_tot : ℕ} (hNs : N = M * s) (hs : 0 < s)
    {e : Fin E_tot} (he : e.1 < M) :
    #((blockHypergraph N M s E_tot).inc e) = s := by
  simp only [blockHypergraph, he, ↓reduceIte]
  trans #(Finset.univ : Finset (Fin s))
  · refine Finset.card_nbij (fun v : Fin N ↦ (⟨v.1 % s, Nat.mod_lt _ hs⟩ : Fin s))
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_ ?_
    · intro v₁ hv₁ v₂ hv₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      have hm : v₁.1 % s = v₂.1 % s := by simpa [Fin.ext_iff] using h
      ext
      rw [← Nat.div_add_mod v₁.1 s, ← Nat.div_add_mod v₂.1 s, hv₁, hv₂, hm]
    · intro i _
      refine ⟨⟨s * e.1 + i.1, by
          have h1 := Nat.mul_le_mul_left s (Nat.succ_le_of_lt he)
          nlinarith [i.2]⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.mul_add_div hs e.1 i.1, Nat.div_eq_of_lt i.2, add_zero]
      · ext
        change (s * e.1 + i.1) % s = i.1
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  · exact Finset.card_fin s

private lemma blockHypergraph_isRegular {N M s E_tot : ℕ} (hNs : N = M * s) (hME : M ≤ E_tot)
    (hs : 0 < s) :
    (blockHypergraph N M s E_tot).IsRegular 1 := by
  intro v _
  have hv_lt : v.1 / s < M := (Nat.div_lt_iff_lt_mul hs).mpr (by linarith [v.2])
  let ev : Fin E_tot := ⟨v.1 / s, hv_lt.trans_le hME⟩
  have hinc : (blockHypergraph N M s E_tot).incEdges v = {ev} := by
    ext e
    simp only [MultiHypergraph.mem_incEdges_iff, Finset.mem_singleton, blockHypergraph,
      Finset.mem_univ, true_and]
    by_cases he : e.1 < M
    · simp only [he, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, ev]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    · simp only [he, ↓reduceIte, Finset.notMem_empty, false_iff]
      intro h; exact he (h ▸ hv_lt)
  rw [MultiHypergraph.degree_def, hinc, Finset.card_singleton]

private lemma card_coveredVerts_blockHypergraph {N M s E_tot : ℕ} (hNs : N = M * s) (hs : 0 < s)
    (B : Finset (Fin E_tot)) :
    #(coveredVerts (blockHypergraph N M s E_tot) B) = #(B ∩ blockActiveEdges M E_tot) * s := by
  let A₀ := blockActiveEdges M E_tot
  have heq : coveredVerts (blockHypergraph N M s E_tot) B =
      (B ∩ A₀).biUnion (blockHypergraph N M s E_tot).inc := by
    ext v
    simp only [mem_coveredVerts, Finset.mem_biUnion, Finset.mem_inter, A₀, blockActiveEdges,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨e, heB, hv⟩ ↦ ⟨e, ⟨heB, ?_⟩, hv⟩, fun ⟨e, ⟨heB, _⟩, hv⟩ ↦ ⟨e, heB, hv⟩⟩
    by_contra hge; simp [blockHypergraph, hge] at hv
  have hdisj : ((B ∩ A₀ : Finset (Fin E_tot)) : Set (Fin E_tot)).PairwiseDisjoint
      (blockHypergraph N M s E_tot).inc := by
    intro e₁ _ e₂ _ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
    by_cases h1 : e₁.1 < M <;> by_cases h2 : e₂.1 < M
    · simp only [blockHypergraph, h1, h2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv₁ hv₂
      exact Fin.ext (hv₁.symm.trans hv₂)
    · simp [blockHypergraph, h2] at hv₂
    · simp [blockHypergraph, h1] at hv₁
    · simp [blockHypergraph, h1] at hv₁
  rw [heq, Finset.card_biUnion hdisj]
  have hsum : ∀ e ∈ B ∩ A₀, #((blockHypergraph N M s E_tot).inc e) = s := fun e he ↦
    card_inc_blockHypergraph_of_lt hNs hs (by simpa [A₀, blockActiveEdges] using
      (Finset.mem_inter.mp he).2)
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul]

private lemma sum_bernoulliWeight_half_inter {α : Type*} [DecidableEq α] {S A₀ : Finset α}
    (hA₀ : A₀ ⊆ S) (Q : Finset α → Prop) [DecidablePred Q] :
    ∑ B ∈ S.powerset.filter (fun B ↦ Q (B ∩ A₀)), bernoulliWeight S (1 / 2) B =
      (#(A₀.powerset.filter Q) : ℝ) * (1 / 2 : ℝ) ^ #A₀ := by
  have hpart : S.powerset.filter (fun B ↦ Q (B ∩ A₀)) =
      (A₀.powerset.filter Q).biUnion (fun T ↦ S.powerset.filter (fun B ↦ B ∩ A₀ = T)) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion]
    refine ⟨fun ⟨hBS, hQ⟩ ↦ ⟨B ∩ A₀, ⟨Finset.inter_subset_right, hQ⟩, hBS, rfl⟩, ?_⟩
    rintro ⟨T, ⟨_, hQT⟩, hBS, rfl⟩; exact ⟨hBS, hQT⟩
  have hdisj : ((A₀.powerset.filter Q : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint
      (fun T ↦ S.powerset.filter (fun B ↦ B ∩ A₀ = T)) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ hB₁ hB₂ ↦
      hne ((Finset.mem_filter.mp hB₁).2.symm.trans (Finset.mem_filter.mp hB₂).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hfib : ∀ T ∈ A₀.powerset.filter Q,
      ∑ B ∈ S.powerset.filter (fun B ↦ B ∩ A₀ = T), bernoulliWeight S (1 / 2) B =
        (1 / 2 : ℝ) ^ #A₀ := by
    intro T hT
    have hTA : T ⊆ A₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hfilt : S.powerset.filter (fun B ↦ B ∩ A₀ = T) =
        S.powerset.filter (fun B ↦ T ⊆ B ∧ Disjoint (A₀ \ T) B) := by
      ext B; simp only [Finset.mem_filter, Finset.mem_powerset]
      refine and_congr_right fun _ ↦
        ⟨fun h ↦ ⟨h ▸ Finset.inter_subset_left, Finset.disjoint_left.mpr fun x hx hxB ↦
          (Finset.mem_sdiff.mp hx).2 (h ▸ Finset.mem_inter.mpr ⟨hxB, (Finset.mem_sdiff.mp hx).1⟩)⟩,
        fun ⟨hTB, hd⟩ ↦ Finset.ext fun x ↦ ⟨fun hx ↦ by_contra fun hxT ↦ Finset.disjoint_left.mp hd
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, hxT⟩) (Finset.mem_inter.mp hx).1,
          fun hxT ↦ Finset.mem_inter.mpr ⟨hTB hxT, hTA hxT⟩⟩⟩
    rw [hfilt, sum_bernoulliWeight_filter_subset_disjoint (hTA.trans hA₀)
      (Finset.sdiff_subset.trans hA₀) disjoint_sdiff_self_right (1 / 2),
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Finset.card_sdiff_of_subset hTA, ← pow_add,
      Nat.add_sub_of_le (Finset.card_le_card hTA)]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]

private lemma sum_bernoulliWeight_half_card_inter_lt {α : Type*} [DecidableEq α]
    {S A₀ : Finset α} {d t : ℕ} (hA₀ : A₀ ⊆ S) (hcard : #A₀ = 2 * d) (htd : t ≤ d)
    (hwin : 2 * (2 * (t : ℝ) + 1) < √(2 * (d : ℝ) + 1)) :
    ∑ B ∈ S.powerset.filter (fun B ↦ #(B ∩ A₀) ≤ d + t), bernoulliWeight S (1 / 2) B < 3 / 4 := by
  rw [sum_bernoulliWeight_half_inter hA₀ (fun T ↦ #T ≤ d + t), hcard]
  set P_le := A₀.powerset.filter (fun T ↦ #T ≤ d + t)
  set P_gt := A₀.powerset.filter (fun T ↦ ¬ #T ≤ d + t)
  set P_lo := P_le.filter (fun T ↦ #T + t < d)
  set P_mid := P_le.filter (fun T ↦ ¬ #T + t < d)
  have htot : #P_le + #P_gt = 2 ^ (2 * d) := by
    simpa [P_le, P_gt, Finset.card_powerset, hcard] using
      Finset.card_filter_add_card_filter_not (fun T ↦ #T ≤ d + t) (s := A₀.powerset)
  have hsplit : #P_lo + #P_mid = #P_le :=
    Finset.card_filter_add_card_filter_not (fun T ↦ #T + t < d) (s := P_le)
  have hsym : #P_lo = #P_gt := by
    refine Finset.card_nbij (fun T ↦ A₀ \ T) ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_coe, P_lo, P_le, Finset.mem_filter, Finset.mem_powerset] at hT
      have hTle : #T ≤ 2 * d := hcard ▸ Finset.card_le_card hT.1.1
      have hsc : #(A₀ \ T) = 2 * d - #T := by rw [Finset.card_sdiff_of_subset hT.1.1, hcard]
      simp only [Finset.mem_coe, P_gt, Finset.mem_filter, Finset.mem_powerset, Finset.sdiff_subset,
        true_and]
      omega
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : T₁ ⊆ A₀ :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT₁).1).1
      have h2 : T₂ ⊆ A₀ :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).1
      simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using
        congrArg (fun U ↦ A₀ \ U) heq
    · intro U hU
      simp only [Finset.mem_coe, P_gt, Finset.mem_filter, Finset.mem_powerset] at hU
      have hUle : #U ≤ 2 * d := hcard ▸ Finset.card_le_card hU.1
      have hsc : #(A₀ \ U) = 2 * d - #U := by rw [Finset.card_sdiff_of_subset hU.1, hcard]
      refine ⟨A₀ \ U, ?_, Finset.sdiff_sdiff_eq_self hU.1⟩
      simp only [Finset.mem_coe, P_lo, P_le, Finset.mem_filter, Finset.mem_powerset,
        Finset.sdiff_subset, true_and]
      omega
  have hmid_le : #P_mid ≤ (2 * t + 1) * d.centralBinom := by
    have hsub : P_mid ⊆ (Finset.Icc (d - t) (d + t)).biUnion (fun j ↦ A₀.powersetCard j) := by
      intro T hT
      simp only [P_mid, P_le, Finset.mem_filter, Finset.mem_powerset] at hT
      exact Finset.mem_biUnion.mpr
        ⟨#T, Finset.mem_Icc.mpr ⟨by omega, hT.1.2⟩, Finset.mem_powersetCard.mpr ⟨hT.1.1, rfl⟩⟩
    calc #P_mid ≤ ∑ j ∈ Finset.Icc (d - t) (d + t), #(A₀.powersetCard j) :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.Icc (d - t) (d + t), d.centralBinom :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [Finset.card_powersetCard, hcard]; exact Nat.choose_le_centralBinom j d
      _ = (2 * t + 1) * d.centralBinom := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; congr 1; omega
  have hcb_pos : (0 : ℝ) < (d.centralBinom : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos d)
  have hmid_real : 2 * (#P_mid : ℝ) < (2 : ℝ) ^ (2 * d) := by
    have h1 : (#P_mid : ℝ) ≤ (2 * (t : ℝ) + 1) * (d.centralBinom : ℝ) := by exact_mod_cast hmid_le
    have h2 := mul_lt_mul_of_pos_left hwin hcb_pos
    have h3 : (d.centralBinom : ℝ) * √(2 * (d : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * d) := by
      simpa [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul] using
        Nat.centralBinom_mul_sqrt_le_four_pow d
    linarith
  have h2le_real : 2 * (#P_le : ℝ) = (2 : ℝ) ^ (2 * d) + (#P_mid : ℝ) := by
    exact_mod_cast (by omega : 2 * #P_le = 2 ^ (2 * d) + #P_mid)
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * d))]
  linarith

private lemma vertexBoundB_flip_two_half_lt : vertexBoundB_flip 2 (1 / 2) (1 / 2) < 7299 := by
  rw [vertexBoundB_flip_def, corThm0Const_def]
  have hexp2 : (4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : Real.log (1 - (1 / 2 : ℝ) * (1 / 2)) ≤ -(1 / 4 : ℝ) :=
    (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))])).trans_eq
      (Real.log_exp _)
  have hlog_sq : (1 / 16 : ℝ) ≤ Real.log (1 - (1 / 2 : ℝ) * (1 / 2)) ^ 2 := by nlinarith
  have hden : (1 / 8 : ℝ) ≤ Real.exp 1 ^ 2 * (1 / 2) * Real.log (1 - (1 / 2 : ℝ) * (1 / 2)) ^ 2 :=
    by nlinarith
  have hdiv : 8 * 114 * ((1 / 2 : ℝ) * 2) /
      (Real.exp 1 ^ 2 * (1 / 2) * Real.log (1 - (1 / 2 : ℝ) * (1 / 2)) ^ 2) ≤ 7296 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

private lemma vertexBoundN_flip_params_le :
    vertexBoundN_flip 2 (1 / 2) 0 (5 / 6) (1 / 2) (1 / 8) ≤ (2 : ℝ) ^ 24 := by
  rw [vertexBoundN_flip_def]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · rw [show (1 - 2 * (0 : ℝ))⁻¹ = 1 by norm_num, Real.rpow_one]; norm_num
  · rw [show (1 - 2 * (0 : ℝ))⁻¹ = 1 by norm_num, Real.rpow_one]; norm_num
  · rw [show ((1 / 8 : ℝ))⁻¹ = (8 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  · set b : ℝ := max (16 / (1 - 2 * (1 / 8 : ℝ)) ^ 2)
      (((1 - 0 - 5 / 6 - 1 / 8) * (1 - 2 * (1 / 8)) - 0) * 2)
    have hb_ge : 1 ≤ b := by dsimp only [b]; norm_num
    have hb_le : b ≤ 32 := by dsimp only [b]; norm_num
    calc b ^ (2 * (1 - 2 * (1 / 8 : ℝ))⁻¹)
        ≤ (32 : ℝ) ^ (2 * (1 - 2 * (1 / 8 : ℝ))⁻¹) :=
          Real.rpow_le_rpow (by linarith) hb_le (by norm_num)
      _ ≤ (32 : ℝ) ^ ((3 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ (2 : ℝ) ^ 24 := by rw [Real.rpow_natCast]; norm_num

private lemma block_mu_gt_witness {a k c : ℕ}
    (ha : 64 ≤ a) (hk : k ≤ a - 1) (hc : a + 64 ≤ c)
    (hwin : 2 * (2 * ((2 ^ k : ℕ) : ℝ) + 1) < √(2 * ((2 ^ (a - 1) : ℕ) : ℝ) + 1))
    (hN_ge : (2 : ℝ) ^ 24 ≤ ((2 ^ c : ℕ) : ℝ))
    (hN_beta : ((2 ^ (c - a) : ℕ) : ℝ) ≤ 2 * ((2 ^ c : ℕ) : ℝ) ^ (5 / 6 : ℝ))
    (hN_eta : 5 * ((2 ^ c : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) * ((2 ^ a : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ))
    (hN_mu : ((2 ^ c : ℕ) : ℝ) ^ (-(1 / 32 : ℝ)) ≤ ((2 : ℝ) ^ 24)⁻¹) :
    ∃ (H : MultiHypergraph (Fin (2 ^ c)) (Fin (2 ^ (c - 1)))) (α β η : ℝ) (γ : unitInterval),
      let μ := (1 - α - β - η) * (1 - 2 * η) - α
      H.verts.Nonempty ∧ H.edges.Nonempty ∧
      α ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ β ∈ Set.Ico (0 : ℝ) 1 ∧
      (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ η ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ 0 < μ ∧
      1 ≤ avgDegree H ∧ 1 < avgUniformity H ∧
      (∀ v ∈ H.verts, (H.degree v : ℝ) ≤ avgDegree H * (#H.verts : ℝ) ^ α) ∧
      (∀ e ∈ H.edges, (#(H.inc e) : ℝ) ≤ avgUniformity H * (#H.verts : ℝ) ^ β) ∧
      vertexBoundN_flip (avgUniformity H) (sparsity H) α β (γ : ℝ) η ≤ (#H.verts : ℝ) ∧
      (ProbabilityTheory.setBernoulli (H.edges : Set (Fin (2 ^ (c - 1)))) γ).real
        {B : Set (Fin (2 ^ (c - 1))) |
          (#(coveredVerts H (restrictFinset H.edges B)) : ℝ) / (#H.verts : ℝ) ≤
            (1 / (#H.verts : ℝ)) * (∑ v ∈ H.verts, (1 - (1 - (γ : ℝ)) ^ (H.degree v))) +
              vertexBoundA_flip (avgUniformity H) (sparsity H) * (#H.verts : ℝ) ^ (-η)} <
        1 - vertexBoundB_flip (avgUniformity H) (sparsity H) (γ : ℝ) * (#H.verts : ℝ) ^ (-μ) := by
  let N := 2 ^ c
  let M := 2 ^ a
  let s := 2 ^ (c - a)
  let E_tot := 2 ^ (c - 1)
  let d := 2 ^ (a - 1)
  let t := 2 ^ k
  have htd : t ≤ d := Nat.pow_le_pow_right two_pos hk
  have hs_pos : 0 < s := Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)
  have hE_pos : 0 < E_tot := Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)
  have hNs : N = M * s := by
    dsimp only [N, M, s]; rw [← pow_add, show a + (c - a) = c by omega]
  have hNE : N = 2 * E_tot := by
    dsimp only [N, E_tot]; rw [← pow_succ', show c - 1 + 1 = c by omega]
  have hM : M = 2 * d := by
    dsimp only [M, d]; rw [← pow_succ', show a - 1 + 1 = a by omega]
  have hME : M ≤ E_tot := Nat.pow_le_pow_right two_pos (by omega)
  let H := blockHypergraph N M s E_tot
  let γ : unitInterval := ⟨1 / 2, by norm_num⟩
  have hN_pos : 0 < N := by omega
  have hV_card : #H.verts = N := Finset.card_fin N
  have hE_card : #H.edges = E_tot := Finset.card_fin E_tot
  have hV_ne : H.verts.Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  have hE_ne : H.edges.Nonempty := ⟨⟨0, hE_pos⟩, Finset.mem_univ _⟩
  have hreg : H.IsRegular 1 := blockHypergraph_isRegular hNs hME hs_pos
  have hd_eq : avgDegree H = 1 := by simpa using avgDegree_of_isRegular hV_ne hreg
  have hr_eq : sparsity H = 1 / 2 := by
    rw [sparsity_def, hE_card, hV_card, hNE]; push_cast
    have hE_ne0 : (E_tot : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE_pos.ne'
    field_simp [hE_ne0]
  have hk_eq : avgUniformity H = 2 := by
    have h := card_edges_mul_avgUniformity_eq hV_ne hE_ne
    rw [hE_card, hV_card, hd_eq] at h
    have hN_cast : (N : ℝ) = 2 * (E_tot : ℝ) := by exact_mod_cast hNE
    rw [hN_cast] at h
    have hE_ne0 : (E_tot : ℝ) > 0 := Nat.cast_pos.mpr hE_pos
    nlinarith
  refine ⟨H, 0, 5 / 6, 1 / 8, γ, hV_ne, hE_ne, by norm_num, by norm_num,
    by simp [γ]; norm_num, by norm_num, by norm_num, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · intro v hv; rw [hreg v hv, hd_eq, Real.rpow_zero]; norm_num
  · intro e _
    have hle : #(H.inc e) ≤ s := by
      by_cases he : e.1 < M
      · exact (card_inc_blockHypergraph_of_lt hNs hs_pos he).le
      · simp [H, blockHypergraph, he]
    rw [hk_eq, hV_card]; exact (Nat.cast_le.mpr hle).trans hN_beta
  · rw [hk_eq, hr_eq, hV_card]; exact vertexBoundN_flip_params_le.trans hN_ge
  · have hγ_val : (γ : ℝ) = 1 / 2 := rfl
    let P : Finset (Fin E_tot) → Prop := fun B ↦
      (#(coveredVerts H B) : ℝ) / (#H.verts : ℝ) ≤
        (1 / (#H.verts : ℝ)) * (∑ v ∈ H.verts, (1 - (1 - (γ : ℝ)) ^ (H.degree v))) +
          vertexBoundA_flip (avgUniformity H) (sparsity H) * (#H.verts : ℝ) ^ (-(1 / 8 : ℝ))
    rw [setBernoulli_real_eq_sum_bernoulliWeight H.edges γ P]
    dsimp only [P]
    rw [hγ_val, hk_eq, hr_eq, hV_card]
    have hmean : (1 / (N : ℝ)) * (∑ v ∈ H.verts, (1 - (1 - (1 / 2 : ℝ)) ^ H.degree v)) = 1 / 2 := by
      have hterm : ∀ v ∈ H.verts, (1 - (1 - (1 / 2 : ℝ)) ^ H.degree v) = 1 / 2 := fun v hv ↦ by
        rw [hreg v hv]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hV_card, nsmul_eq_mul]
      have hN_ne0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      field_simp [hN_ne0]
    rw [hmean]
    let A₀ := blockActiveEdges M E_tot
    have hA₀_sub : A₀ ⊆ H.edges := Finset.subset_univ _
    have hA₀_card : #A₀ = 2 * d := by
      rw [← hM, ← Finset.card_fin M]
      symm
      refine Finset.card_nbij (fun i : Fin M ↦ (⟨i.1, i.2.trans_le hME⟩ : Fin E_tot))
        (fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩))
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_
      intro e he
      have he_lt : e.1 < M := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
      exact ⟨⟨e.1, he_lt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
    have hsub_filt : H.edges.powerset.filter (fun B ↦
        (#(coveredVerts H B) : ℝ) / (N : ℝ) ≤
          1 / 2 + vertexBoundA_flip 2 (1 / 2) * (N : ℝ) ^ (-(1 / 8 : ℝ))) ⊆
        H.edges.powerset.filter (fun B ↦ #(B ∩ A₀) ≤ d + t) := by
      intro B hB
      rw [Finset.mem_filter] at hB ⊢
      refine ⟨hB.1, ?_⟩
      have hcov := card_coveredVerts_blockHypergraph hNs hs_pos B
      have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
      have hM_posNat : 0 < M := by
        by_contra h0
        have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
        rw [hM0, zero_mul] at hNs
        exact hN_pos.ne' hNs
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_posNat
      have hdiv_eq : (#(coveredVerts H B) : ℝ) / (N : ℝ) = (#(B ∩ A₀) : ℝ) / (M : ℝ) := by
        rw [hcov]
        have hN_real : (N : ℝ) = (M : ℝ) * (s : ℝ) := by exact_mod_cast hNs
        rw [hN_real, Nat.cast_mul]
        exact mul_div_mul_right _ _ hs_ne
      have hA_val : vertexBoundA_flip 2 (1 / 2) = 5 := by rw [vertexBoundA_flip_def]; norm_num
      have hle1 := hB.2
      rw [hdiv_eq, hA_val, div_le_iff₀ hM_pos, add_mul] at hle1
      have hhalfM : (1 / 2 : ℝ) * (M : ℝ) = (d : ℝ) := by rw [hM]; push_cast; ring
      have hle2 : (#(B ∩ A₀) : ℝ) ≤ ((d + t : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hle2
    have hprob_le : ∑ B ∈ H.edges.powerset.filter (fun B ↦
          (#(coveredVerts H B) : ℝ) / (N : ℝ) ≤
            1 / 2 + vertexBoundA_flip 2 (1 / 2) * (N : ℝ) ^ (-(1 / 8 : ℝ))),
          bernoulliWeight H.edges (1 / 2) B < 3 / 4 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_filt fun _ _ _ ↦
        bernoulliWeight_nonneg (by norm_num)).trans_lt
        (sum_bernoulliWeight_half_card_inter_lt hA₀_sub hA₀_card htd hwin)
    have hμ_eq : -((1 - (0 : ℝ) - 5 / 6 - 1 / 8) * (1 - 2 * (1 / 8)) - 0) = -(1 / 32 : ℝ) := by
      norm_num
    rw [hμ_eq]
    have hB_pos : 0 ≤ vertexBoundB_flip 2 (1 / 2) (1 / 2) := by
      rw [vertexBoundB_flip_def, corThm0Const_def]; positivity
    have hprod_lt : vertexBoundB_flip 2 (1 / 2) (1 / 2) * (N : ℝ) ^ (-(1 / 32 : ℝ)) < 1 / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hN_mu hB_pos
      have h2 : vertexBoundB_flip 2 (1 / 2) (1 / 2) * ((2 : ℝ) ^ 24)⁻¹ <
          7299 * ((2 : ℝ) ^ 24)⁻¹ :=
        mul_lt_mul_of_pos_right vertexBoundB_flip_two_half_lt (by positivity)
      exact h1.trans_lt (h2.trans (by norm_num))
    linarith

/-- Without the hypothesis `μ ≤ 1 - β - 2 * η`, Proposition `PR:vertex-upper-bound-flip` fails on
`Fin (2 ^ 768)` with `2 ^ 767` edges (`2 ^ 128` disjoint blocks of size `2 ^ 640` and
`2 ^ 767 - 2 ^ 128` empty edges) at `α = 0`, `β = 5 / 6`, `γ = 1 / 2`, and `η = 1 / 8`
(`μ = 1 / 32 > 0`), even though `1 ≤ avgDegree H`, `1 < avgUniformity H`, all degree/uniformity
caps hold, and `vertexBoundN_flip k r α β γ η ≤ #H.verts`. -/
theorem counterexample_vertex_upper_bound_mu_gt :
    ∃ (H : MultiHypergraph (Fin (2 ^ 768)) (Fin (2 ^ 767))) (α β η : ℝ) (γ : unitInterval),
      let μ := (1 - α - β - η) * (1 - 2 * η) - α
      H.verts.Nonempty ∧ H.edges.Nonempty ∧
      α ∈ Set.Ico (0 : ℝ) (1 / 2) ∧ β ∈ Set.Ico (0 : ℝ) 1 ∧
      (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ η ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ 0 < μ ∧
      1 ≤ avgDegree H ∧ 1 < avgUniformity H ∧
      (∀ v ∈ H.verts, (H.degree v : ℝ) ≤ avgDegree H * (#H.verts : ℝ) ^ α) ∧
      (∀ e ∈ H.edges, (#(H.inc e) : ℝ) ≤ avgUniformity H * (#H.verts : ℝ) ^ β) ∧
      vertexBoundN_flip (avgUniformity H) (sparsity H) α β (γ : ℝ) η ≤ (#H.verts : ℝ) ∧
      (ProbabilityTheory.setBernoulli (H.edges : Set (Fin (2 ^ 767))) γ).real
        {B : Set (Fin (2 ^ 767)) |
          (#(coveredVerts H (restrictFinset H.edges B)) : ℝ) / (#H.verts : ℝ) ≤
            (1 / (#H.verts : ℝ)) * (∑ v ∈ H.verts, (1 - (1 - (γ : ℝ)) ^ (H.degree v))) +
              vertexBoundA_flip (avgUniformity H) (sparsity H) * (#H.verts : ℝ) ^ (-η)} <
        1 - vertexBoundB_flip (avgUniformity H) (sparsity H) (γ : ℝ) * (#H.verts : ℝ) ^ (-μ) := by
  have hw := block_mu_gt_witness (a := 128) (k := 61) (c := 768)
    (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_
  · rw [show (768 - 1 : ℕ) = 767 by decide] at hw
    exact hw
  · rw [show (128 - 1 : ℕ) = 127 by decide, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hlt : 2 * (2 * (2 : ℝ) ^ 61 + 1) < (2 : ℝ) ^ 64 := by
      rw [show (64 : ℕ) = 61 + 3 by norm_num, pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num]
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 61)]
    refine hlt.trans_le (Real.le_sqrt_of_sq_le ?_)
    rw [← pow_mul, show 64 * 2 = 127 + 1 by norm_num, pow_succ']
    linarith
  · rw [Nat.cast_pow, Nat.cast_ofNat]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  · rw [show (768 - 128 : ℕ) = 640 by decide, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast 2 768, ← Real.rpow_mul (by norm_num),
      show ((768 : ℕ) : ℝ) * (5 / 6 : ℝ) = ((640 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ 640 := pow_nonneg (by norm_num) 640
    exact le_mul_of_one_le_left hnn (by norm_num)
  · rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 768,
      ← Real.rpow_mul (by norm_num),
      show ((768 : ℕ) : ℝ) * -(1 / 8 : ℝ) = -((96 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, show (128 : ℕ) = 96 + 32 by norm_num,
      pow_add, show (61 : ℕ) = 29 + 32 by norm_num, pow_add]
    have h96 : (2 : ℝ) ^ 96 ≠ 0 := by positivity
    have h32 : (0 : ℝ) ≤ (2 : ℝ) ^ 32 := by positivity
    have h5 : (5 : ℝ) ≤ (2 : ℝ) ^ 29 := by norm_num
    calc 5 * ((2 : ℝ) ^ 96)⁻¹ * ((2 : ℝ) ^ 96 * (2 : ℝ) ^ 32)
        = 5 * (2 : ℝ) ^ 32 := by field_simp [h96]
      _ ≤ (2 : ℝ) ^ 29 * (2 : ℝ) ^ 32 := mul_le_mul_of_nonneg_right h5 h32
  · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 768, ← Real.rpow_mul (by norm_num),
      show ((768 : ℕ) : ℝ) * -(1 / 32 : ℝ) = -((24 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]

/-! ### 13. Reversed inequality direction in `RM:limit_of_rand_disp` and `EQ:rk_m_ineq` -/

/-- For every `p ∈ (0, 1)`, `k : ℝ`, and `0 < ε < Real.exp (-(1 - p) * k + 1)`, the un-flipped
inequality `r * k ≤ ε⁻¹ * (Real.log ((1 - p)⁻¹) + 1) + (r / (1 - p)) * (Real.log (ε⁻¹) + 1)`
printed in Remark `RM:limit_of_rand_disp` (and a fortiori the `+ 1` variant in `EQ:rk_m_ineq`)
holds for every `r > 0`, refuting the literal claim that it has no positive solution `r > 0`. -/
theorem counterexample_rk_m_ineq_direction {p k ε : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hε0 : 0 < ε)
    (hε1 : ε < Real.exp (-(1 - p) * k + 1)) :
    ∀ r : ℝ, 0 < r →
      r * k ≤ ε⁻¹ * (Real.log ((1 - p)⁻¹) + 1) + (r / (1 - p)) * (Real.log (ε⁻¹) + 1) := by
  intro r hr
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have h1p_lt : 1 - p < 1 := by linarith [hp.1]
  have hlog_1p : 0 < Real.log ((1 - p)⁻¹) := Real.log_pos ((one_lt_inv₀ h1p).mpr h1p_lt)
  have hterm1 : 0 < ε⁻¹ * (Real.log ((1 - p)⁻¹) + 1) := by positivity
  have hlog_ε : Real.log ε < -(1 - p) * k + 1 :=
    (Real.log_lt_log hε0 hε1).trans_eq (Real.log_exp _)
  have hlog_inv : (1 - p) * k < Real.log (ε⁻¹) + 1 := by rw [Real.log_inv]; linarith
  have hterm2 : r * k < (r / (1 - p)) * (Real.log (ε⁻¹) + 1) := by
    have hmul := mul_lt_mul_of_pos_left hlog_inv (div_pos hr h1p)
    have hcancel : (r / (1 - p)) * ((1 - p) * k) = r * k := by field_simp [h1p.ne']
    linarith
  linarith


/-! ### 14. Strict boundary `b < 1` in modified Markov lemma (`LM:Markov-modified`) -/

/-- At `b = 1` with `X = 0` and empty event `S = ∅` on the Dirac probability space
`Measure.dirac ()`, `(Measure.dirac ()).real S = 0 ≥ 1 - b` holds while
`(Measure.dirac ()).real {ω | ∫ ω', X ω' ∂Measure.dirac () - 2 * b ≤ X ω ∧ ω ∈ S} = 0`, showing
that `LM:Markov-modified` requires `b < 1` rather than `b ≤ 1`. -/
theorem counterexample_markov_modified_b_one :
    ∃ (μ : Measure Unit) (_ : IsProbabilityMeasure μ) (X : Unit → ℝ) (S : Set Unit) (b : ℝ),
      (∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) ∧
      b ∈ Set.Icc (0 : ℝ) 1 ∧
      1 - b ≤ μ.real S ∧
      μ.real {ω | (∫ ω', X ω' ∂μ) - 2 * b ≤ X ω ∧ ω ∈ S} = 0 :=
  ⟨Measure.dirac (), inferInstance, fun _ ↦ 0, ∅, 1,
    fun _ ↦ ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, by simp, by simp⟩

end

end Papers.arxiv_2601_20039
