module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Chuan Liu, Xu Yang, "Exact
   three-component covers in 2-coloured random bipartite graphs", arXiv:2609.17567,
   https://arxiv.org/abs/2609.17567. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_17567/README.md.
-/

public import PaperLib.Probability.Combinatorics.BipartiteRandomGraph
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Degree and Codegree Concentration in Binomial Random Bipartite Graphs

This module formalizes the vertex-degree and common-neighbourhood (codegree) concentration
lemma for $G(n, n, p)$ from Xiao-Chuan Liu and Xu Yang's paper *"Exact three-component covers
in 2-coloured random bipartite graphs"* (`arXiv:2609.17567`):

- `Papers.arxiv_2609_17567.degree_codegree`: when $p(n) \gg \sqrt{\log n / n}$, with high
  probability every vertex of $G \sim G(n, n, p)$ has degree in
  $[\frac{1}{2} p n, \frac{3}{2} p n]$ and every pair of distinct vertices in the same
  bipartition class has common neighbourhood size in $[\frac{1}{2} p^2 n, \frac{3}{2} p^2 n]$.

## Main declarations

- `Papers.arxiv_2609_17567.degree_codegree`

## Source correspondence

Corresponds to `3cps725.tex`, Section 2:
- `\label{degree_codegree}`: `Papers.arxiv_2609_17567.degree_codegree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17567

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

section DegreeAndCodegree

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log n := by
  have hexp : Real.exp 1 < n := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hexp

private lemma log_div_nat_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) : 0 < Real.log n / n :=
  div_pos (by linarith [one_lt_log_of_three_le hn]) (by positivity)

private lemma tendsto_exp_sub_mul_log_atTop {f : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.exp ((c - f n) * Real.log n)) atTop (nhds 0) := by
  have hsub : Tendsto (fun n : ℕ ↦ c - f n) atTop atBot :=
    tendsto_atTop_atBot.mpr fun b ↦
      eventually_atTop.mp ((hf.eventually_ge_atTop (c - b)).mono fun n hn ↦ by linarith)
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (c - f n)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop 3, hf.eventually_ge_atTop c] with n hn hfn
  have hlog : 1 ≤ Real.log n := (one_lt_log_of_three_le hn).le
  have hnonneg : 0 ≤ f n - c := sub_nonneg.mpr hfn
  have hmul : f n - c ≤ (f n - c) * Real.log n := le_mul_of_one_le_right hnonneg hlog
  refine Real.exp_le_exp.mpr ?_
  linarith

private lemma finite_simpleGraph_fin_sum (n : ℕ) : Finite (SimpleGraph (Fin n ⊕ Fin n)) := by
  classical
  exact Finite.of_injective SimpleGraph.Adj SimpleGraph.adj_injective

private lemma prob_real_eq_one_sub_compl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S) :
    μ.real S = 1 - μ.real Sᶜ := by
  have hadd := measureReal_add_measureReal_compl (μ := μ) hS
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hadd ⊢
  linarith

/-- When $p(n) \gg \sqrt{\log n / n}$, with high probability every vertex of $G \sim G(n, n, p)$
has degree in $[\frac{1}{2} p n, \frac{3}{2} p n]$ and every pair of distinct vertices in the same
bipartition class has common neighbourhood size in $[\frac{1}{2} p^2 n, \frac{3}{2} p^2 n]$. -/
theorem degree_codegree {p : ℕ → unitInterval}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) / Real.sqrt (Real.log n / n))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real
        {G : SimpleGraph (Fin n ⊕ Fin n) |
          (∀ v : Fin n ⊕ Fin n,
            (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ)) ≤ ((G.neighborSet v).ncard : ℝ) ∧
            ((G.neighborSet v).ncard : ℝ) ≤ (1 + (1 / 2 : ℝ)) * (n * (p n : ℝ))) ∧
          (∀ u v : Fin n, u ≠ v →
            (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2) ≤
              ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ) ∧
            ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ) ≤
              (1 + (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2)) ∧
          (∀ u v : Fin n, u ≠ v →
            (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2) ≤
              ((G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).ncard : ℝ) ∧
            ((G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).ncard : ℝ) ≤
              (1 + (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2))})
      Filter.atTop (nhds 1) := by
  classical
  let Good : (n : ℕ) → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n ⊕ Fin n) |
      (∀ v : Fin n ⊕ Fin n,
        (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ)) ≤ ((G.neighborSet v).ncard : ℝ) ∧
        ((G.neighborSet v).ncard : ℝ) ≤ (1 + (1 / 2 : ℝ)) * (n * (p n : ℝ))) ∧
      (∀ u v : Fin n, u ≠ v →
        (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2) ≤
          ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ) ∧
        ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ) ≤
          (1 + (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2)) ∧
      (∀ u v : Fin n, u ≠ v →
        (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2) ≤
          ((G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).ncard : ℝ) ∧
        ((G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).ncard : ℝ) ≤
          (1 + (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2))}
  have hbad_bound : ∀ n : ℕ,
      (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real (Good n)ᶜ ≤
        8 * ((n : ℝ) ^ 2 * Real.exp (-(n * (p n : ℝ) ^ 2) / 12)) := by
    intro n
    let μ := SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)
    let M : ℝ := Real.exp (-(n * (p n : ℝ) ^ 2) / 12)
    have hM_nonneg : 0 ≤ M := (Real.exp_pos _).le
    have hp_sq_le : (p n : ℝ) ^ 2 ≤ (p n : ℝ) := by
      nlinarith [(p n).2.1, (p n).2.2]
    have hnp_sq_nonneg : 0 ≤ (n : ℝ) * (p n : ℝ) ^ 2 := by positivity
    have hnp_sq_le : (n : ℝ) * (p n : ℝ) ^ 2 ≤ (n : ℝ) * (p n : ℝ) :=
      mul_le_mul_of_nonneg_left hp_sq_le (Nat.cast_nonneg n)
    have hexp_deg_lo : Real.exp (-(n * (p n : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2) ≤ M :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_deg_hi : Real.exp (-(n * (p n : ℝ)) * (1 / 2 : ℝ) ^ 2 / 3) ≤ M :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_cod_lo : Real.exp (-(n * (p n : ℝ) ^ 2) * (1 / 2 : ℝ) ^ 2 / 2) ≤ M :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_cod_hi : Real.exp (-(n * (p n : ℝ) ^ 2) * (1 / 2 : ℝ) ^ 2 / 3) ≤ M :=
      Real.exp_le_exp.mpr (by linarith)
    let offDiag : Finset (Fin n × Fin n) :=
      (Finset.univ ×ˢ Finset.univ).filter fun uv ↦ uv.1 ≠ uv.2
    let B1 : Fin n → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun a ↦
      {G | ((G.neighborSet (Sum.inl a)).ncard : ℝ) ≤ (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ))}
    let B2 : Fin n → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun a ↦
      {G | (1 + (1 / 2 : ℝ)) * (n * (p n : ℝ)) ≤ ((G.neighborSet (Sum.inl a)).ncard : ℝ)}
    let B3 : Fin n → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun b ↦
      {G | ((G.neighborSet (Sum.inr b)).ncard : ℝ) ≤ (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ))}
    let B4 : Fin n → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun b ↦
      {G | (1 + (1 / 2 : ℝ)) * (n * (p n : ℝ)) ≤ ((G.neighborSet (Sum.inr b)).ncard : ℝ)}
    let B5 : Fin n × Fin n → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun uv ↦
      {G | ((G.neighborSet (Sum.inl uv.1) ∩ G.neighborSet (Sum.inl uv.2)).ncard : ℝ) ≤
        (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2)}
    let B6 : Fin n × Fin n → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun uv ↦
      {G | (1 + (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2) ≤
        ((G.neighborSet (Sum.inl uv.1) ∩ G.neighborSet (Sum.inl uv.2)).ncard : ℝ)}
    let B7 : Fin n × Fin n → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun uv ↦
      {G | ((G.neighborSet (Sum.inr uv.1) ∩ G.neighborSet (Sum.inr uv.2)).ncard : ℝ) ≤
        (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2)}
    let B8 : Fin n × Fin n → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun uv ↦
      {G | (1 + (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2) ≤
        ((G.neighborSet (Sum.inr uv.1) ∩ G.neighborSet (Sum.inr uv.2)).ncard : ℝ)}
    have hsub : (Good n)ᶜ ⊆
        (⋃ a ∈ (Finset.univ : Finset (Fin n)), B1 a ∪ B2 a) ∪
        (⋃ b ∈ (Finset.univ : Finset (Fin n)), B3 b ∪ B4 b) ∪
        ((⋃ uv ∈ offDiag, B5 uv ∪ B6 uv) ∪ (⋃ uv ∈ offDiag, B7 uv ∪ B8 uv)) := by
      intro G hG
      simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall] at hG
      by_cases h1 : ∀ v : Fin n ⊕ Fin n,
          (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ)) ≤ ((G.neighborSet v).ncard : ℝ) ∧
          ((G.neighborSet v).ncard : ℝ) ≤ (1 + (1 / 2 : ℝ)) * (n * (p n : ℝ))
      · by_cases h2 : ∀ u v : Fin n, u ≠ v →
            (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2) ≤
              ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ) ∧
            ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ) ≤
              (1 + (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2)
        · obtain ⟨u, v, huv, hbad⟩ := hG h1 h2
          have huv_mem : (u, v) ∈ offDiag :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              huv⟩
          refine Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨(u, v), huv_mem, ?_⟩))
          by_cases hlt : (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2) ≤
              ((G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).ncard : ℝ)
          · exact Or.inr (le_of_not_ge (hbad hlt))
          · exact Or.inl (le_of_not_ge hlt)
        · push Not at h2
          obtain ⟨u, v, huv, hbad⟩ := h2
          have huv_mem : (u, v) ∈ offDiag :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              huv⟩
          refine Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨(u, v), huv_mem, ?_⟩))
          by_cases hlt : (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2) ≤
              ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ)
          · exact Or.inr (hbad hlt).le
          · exact Or.inl (le_of_not_ge hlt)
      · push Not at h1
        obtain ⟨v, hbad⟩ := h1
        rcases v with a | b
        · refine Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨a, Finset.mem_univ a, ?_⟩))
          by_cases hlt : (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ)) ≤
              ((G.neighborSet (Sum.inl a)).ncard : ℝ)
          · exact Or.inr (hbad hlt).le
          · exact Or.inl (le_of_not_ge hlt)
        · refine Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨b, Finset.mem_univ b, ?_⟩))
          by_cases hlt : (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ)) ≤
              ((G.neighborSet (Sum.inr b)).ncard : ℝ)
          · exact Or.inr (hbad hlt).le
          · exact Or.inl (le_of_not_ge hlt)
    have hB12 : ∀ a ∈ (Finset.univ : Finset (Fin n)), μ.real (B1 a ∪ B2 a) ≤ 2 * M := by
      intro a _
      have h1 := SimpleGraph.bipartiteRandom_real_ncard_neighborSet_inl_le_mul
        (A := Fin n) (B := Fin n) (p n) a (δ := 1 / 2) (by norm_num)
      have h2 := SimpleGraph.bipartiteRandom_real_one_add_mul_le_ncard_neighborSet_inl
        (A := Fin n) (B := Fin n) (p n) a (δ := 1 / 2) (by norm_num) (by norm_num)
      rw [Fintype.card_fin] at h1 h2
      change μ.real (B1 a) ≤ _ at h1
      change μ.real (B2 a) ≤ _ at h2
      exact (measureReal_union_le _ _).trans
        (by linarith [h1.trans hexp_deg_lo, h2.trans hexp_deg_hi])
    have hB34 : ∀ b ∈ (Finset.univ : Finset (Fin n)), μ.real (B3 b ∪ B4 b) ≤ 2 * M := by
      intro b _
      have h3 := SimpleGraph.bipartiteRandom_real_ncard_neighborSet_inr_le_mul
        (A := Fin n) (B := Fin n) (p n) b (δ := 1 / 2) (by norm_num)
      have h4 := SimpleGraph.bipartiteRandom_real_one_add_mul_le_ncard_neighborSet_inr
        (A := Fin n) (B := Fin n) (p n) b (δ := 1 / 2) (by norm_num) (by norm_num)
      rw [Fintype.card_fin] at h3 h4
      change μ.real (B3 b) ≤ _ at h3
      change μ.real (B4 b) ≤ _ at h4
      exact (measureReal_union_le _ _).trans
        (by linarith [h3.trans hexp_deg_lo, h4.trans hexp_deg_hi])
    have hB56 : ∀ uv ∈ offDiag, μ.real (B5 uv ∪ B6 uv) ≤ 2 * M := by
      intro uv huv
      have huv' : uv.1 ≠ uv.2 := (Finset.mem_filter.mp huv).2
      have h5 := SimpleGraph.bipartiteRandom_real_codegree_inl_le_mul
        (A := Fin n) (B := Fin n) (p n) uv.1 uv.2 huv' (δ := 1 / 2) (by norm_num)
      have h6 := SimpleGraph.bipartiteRandom_real_one_add_mul_le_codegree_inl
        (A := Fin n) (B := Fin n) (p n) uv.1 uv.2 huv' (δ := 1 / 2) (by norm_num) (by norm_num)
      rw [Fintype.card_fin] at h5 h6
      change μ.real (B5 uv) ≤ _ at h5
      change μ.real (B6 uv) ≤ _ at h6
      exact (measureReal_union_le _ _).trans
        (by linarith [h5.trans hexp_cod_lo, h6.trans hexp_cod_hi])
    have hB78 : ∀ uv ∈ offDiag, μ.real (B7 uv ∪ B8 uv) ≤ 2 * M := by
      intro uv huv
      have huv' : uv.1 ≠ uv.2 := (Finset.mem_filter.mp huv).2
      have h7 := SimpleGraph.bipartiteRandom_real_codegree_inr_le_mul
        (A := Fin n) (B := Fin n) (p n) uv.1 uv.2 huv' (δ := 1 / 2) (by norm_num)
      have h8 := SimpleGraph.bipartiteRandom_real_one_add_mul_le_codegree_inr
        (A := Fin n) (B := Fin n) (p n) uv.1 uv.2 huv' (δ := 1 / 2) (by norm_num) (by norm_num)
      rw [Fintype.card_fin] at h7 h8
      change μ.real (B7 uv) ≤ _ at h7
      change μ.real (B8 uv) ≤ _ at h8
      exact (measureReal_union_le _ _).trans
        (by linarith [h7.trans hexp_cod_lo, h8.trans hexp_cod_hi])
    have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnat : n ≤ n ^ 2 := by nlinarith
      exact_mod_cast hnat
    have hoff_card : (offDiag.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hle : offDiag.card ≤ (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
      have hleR : (offDiag.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hle
      simpa [sq] using hleR
    have hs1 : μ.real (⋃ a ∈ (Finset.univ : Finset (Fin n)), B1 a ∪ B2 a) ≤
        2 * ((n : ℝ) ^ 2 * M) := by
      calc μ.real (⋃ a ∈ (Finset.univ : Finset (Fin n)), B1 a ∪ B2 a)
          ≤ ∑ a ∈ (Finset.univ : Finset (Fin n)), μ.real (B1 a ∪ B2 a) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _a ∈ (Finset.univ : Finset (Fin n)), (2 * M) := Finset.sum_le_sum hB12
        _ = (n : ℝ) * (2 * M) := by simp
        _ ≤ (n : ℝ) ^ 2 * (2 * M) :=
            mul_le_mul_of_nonneg_right hn_le_sq (by positivity)
        _ = 2 * ((n : ℝ) ^ 2 * M) := by ring
    have hs2 : μ.real (⋃ b ∈ (Finset.univ : Finset (Fin n)), B3 b ∪ B4 b) ≤
        2 * ((n : ℝ) ^ 2 * M) := by
      calc μ.real (⋃ b ∈ (Finset.univ : Finset (Fin n)), B3 b ∪ B4 b)
          ≤ ∑ b ∈ (Finset.univ : Finset (Fin n)), μ.real (B3 b ∪ B4 b) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _b ∈ (Finset.univ : Finset (Fin n)), (2 * M) := Finset.sum_le_sum hB34
        _ = (n : ℝ) * (2 * M) := by simp
        _ ≤ (n : ℝ) ^ 2 * (2 * M) :=
            mul_le_mul_of_nonneg_right hn_le_sq (by positivity)
        _ = 2 * ((n : ℝ) ^ 2 * M) := by ring
    have hs3 : μ.real (⋃ uv ∈ offDiag, B5 uv ∪ B6 uv) ≤ 2 * ((n : ℝ) ^ 2 * M) := by
      calc μ.real (⋃ uv ∈ offDiag, B5 uv ∪ B6 uv)
          ≤ ∑ uv ∈ offDiag, μ.real (B5 uv ∪ B6 uv) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _uv ∈ offDiag, (2 * M) := Finset.sum_le_sum hB56
        _ = (offDiag.card : ℝ) * (2 * M) := by simp
        _ ≤ (n : ℝ) ^ 2 * (2 * M) :=
            mul_le_mul_of_nonneg_right hoff_card (by positivity)
        _ = 2 * ((n : ℝ) ^ 2 * M) := by ring
    have hs4 : μ.real (⋃ uv ∈ offDiag, B7 uv ∪ B8 uv) ≤ 2 * ((n : ℝ) ^ 2 * M) := by
      calc μ.real (⋃ uv ∈ offDiag, B7 uv ∪ B8 uv)
          ≤ ∑ uv ∈ offDiag, μ.real (B7 uv ∪ B8 uv) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _uv ∈ offDiag, (2 * M) := Finset.sum_le_sum hB78
        _ = (offDiag.card : ℝ) * (2 * M) := by simp
        _ ≤ (n : ℝ) ^ 2 * (2 * M) :=
            mul_le_mul_of_nonneg_right hoff_card (by positivity)
        _ = 2 * ((n : ℝ) ^ 2 * M) := by ring
    calc μ.real (Good n)ᶜ
        ≤ μ.real ((⋃ a ∈ (Finset.univ : Finset (Fin n)), B1 a ∪ B2 a) ∪
            (⋃ b ∈ (Finset.univ : Finset (Fin n)), B3 b ∪ B4 b) ∪
            ((⋃ uv ∈ offDiag, B5 uv ∪ B6 uv) ∪ (⋃ uv ∈ offDiag, B7 uv ∪ B8 uv))) :=
          measureReal_mono hsub
      _ ≤ μ.real ((⋃ a ∈ (Finset.univ : Finset (Fin n)), B1 a ∪ B2 a) ∪
            (⋃ b ∈ (Finset.univ : Finset (Fin n)), B3 b ∪ B4 b)) +
          μ.real ((⋃ uv ∈ offDiag, B5 uv ∪ B6 uv) ∪ (⋃ uv ∈ offDiag, B7 uv ∪ B8 uv)) :=
          measureReal_union_le _ _
      _ ≤ (μ.real (⋃ a ∈ (Finset.univ : Finset (Fin n)), B1 a ∪ B2 a) +
            μ.real (⋃ b ∈ (Finset.univ : Finset (Fin n)), B3 b ∪ B4 b)) +
          (μ.real (⋃ uv ∈ offDiag, B5 uv ∪ B6 uv) +
            μ.real (⋃ uv ∈ offDiag, B7 uv ∪ B8 uv)) :=
          add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
      _ ≤ 8 * ((n : ℝ) ^ 2 * M) := by linarith
  let α : ℕ → ℝ := fun n ↦ (p n : ℝ) / Real.sqrt (Real.log n / n)
  have hα_sq_div : Tendsto (fun n : ℕ ↦ α n ^ 2 / 12) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hp).atTop_div_const (by norm_num)
  have hexp_lim : Tendsto (fun n : ℕ ↦ 8 * Real.exp ((2 - α n ^ 2 / 12) * Real.log n))
      atTop (nhds 0) := by
    simpa using (tendsto_exp_sub_mul_log_atTop hα_sq_div 2).const_mul 8
  have hcompl_lim : Tendsto
      (fun n : ℕ ↦ (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real (Good n)ᶜ)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    refine (hbad_bound n).trans ?_
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log n := by linarith [one_lt_log_of_three_le hn]
    have hlog_div : 0 < Real.log n / n := log_div_nat_pos_of_three_le hn
    have hsq_eq : (n : ℝ) ^ 2 * Real.exp (-(n * (p n : ℝ) ^ 2) / 12) =
        Real.exp ((2 - α n ^ 2 / 12) * Real.log n) := by
      have hn_sq : (n : ℝ) ^ 2 = Real.exp (2 * Real.log n) := by
        rw [show (2 : ℝ) * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num,
          Real.exp_nat_mul, Real.exp_log hn_pos]
      have hnp : (n : ℝ) * (p n : ℝ) ^ 2 = α n ^ 2 * Real.log n := by
        dsimp [α]
        rw [div_pow, Real.sq_sqrt hlog_div.le]
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hlog_ne : Real.log n ≠ 0 := hlog_pos.ne'
        field_simp
      rw [hn_sq, hnp, ← Real.exp_add]
      congr 1
      ring
    rw [hsq_eq]
  have hgood_eq : (fun n : ℕ ↦ (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real (Good n)) =
      (fun n : ℕ ↦ 1 - (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real (Good n)ᶜ) := by
    funext n
    have : Finite (SimpleGraph (Fin n ⊕ Fin n)) := finite_simpleGraph_fin_sum n
    exact prob_real_eq_one_sub_compl _ (Set.toFinite (Good n)).measurableSet
  rw [hgood_eq]
  simpa using tendsto_const_nhds.sub hcompl_lim

end DegreeAndCodegree

end Papers.arxiv_2609_17567
