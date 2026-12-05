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

public import PaperLib.Combinatorics.EdgeColoring.ColorSubgraph
public import PaperLib.Probability.Combinatorics.BipartiteRandomGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Notation
public import Papers.arxiv_2609_17567.CrossingsAndComponents
public import Papers.arxiv_2609_17567.MonochromaticCover

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Combinatorics.SimpleGraph.Finite
import Papers.arxiv_2609_17567.AlternatingExpansion
import Papers.arxiv_2609_17567.DegreeAndCodegree
import Papers.arxiv_2609_17567.SmallComplementAndExtremal
import Papers.arxiv_2609_17567.UniformLognExpansion
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Exact Three-Component Monochromatic Covers in Random Bipartite Graphs

This module combines the deterministic case analysis and probabilistic concentration bounds from
Xiao-Chuan Liu and Xu Yang's paper *"Exact three-component covers in 2-coloured random bipartite
graphs"* (`arXiv:2609.17567`) to prove the main theorem:

- `Papers.arxiv_2609_17567.hasMonochromaticCover_three_of_pseudorandom`: deterministic
  three-component cover theorem under the bipartite pseudorandomness conditions.
- `Papers.arxiv_2609_17567.three_component_bipartite`: when
  $p(n) \gg \sqrt{\log n / n}$, with high probability every 2-edge-colouring of
  $G \sim G(n, n, p(n))$ admits a cover of its vertex set by at most three monochromatic
  connected components.

## Main declarations

- `Papers.arxiv_2609_17567.hasMonochromaticCover_three_of_pseudorandom`
- `Papers.arxiv_2609_17567.three_component_bipartite`

## Source correspondence

`3cps725.tex`, Section 1 and Section 3:
- `\label{thm:three-component-bipartite}`:
  `Papers.arxiv_2609_17567.three_component_bipartite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17567

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Topology

section ThreeComponentCover

private lemma log_gt_one_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log n := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

private lemma finite_simpleGraph_fin_sum (n : ℕ) : Finite (SimpleGraph (Fin n ⊕ Fin n)) := by
  classical
  exact Finite.of_injective SimpleGraph.Adj SimpleGraph.adj_injective

private lemma prob_real_eq_one_sub_compl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S : Set Ω} (hS : MeasurableSet S) :
    μ.real S = 1 - μ.real Sᶜ := by
  have hadd := measureReal_add_measureReal_compl (μ := μ) hS
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hadd ⊢
  linarith

/-- Deterministic assembly of Cases 1, 2, and 3: any bipartite graph `G ≤ K_{n,n}` satisfying
the pseudorandomness conditions admits a 3-component monochromatic cover for every 2-colouring
`C`. -/
theorem hasMonochromaticCover_three_of_pseudorandom {n : ℕ} (hn : 3 ≤ n)
    (hn_size : 400 * Real.sqrt (n * Real.log n) ≤ (n : ℝ))
    {G : SimpleGraph (Fin n ⊕ Fin n)} (hbip : G ≤ completeBipartiteGraph (Fin n) (Fin n))
    (hdeg : ∀ v : Fin n ⊕ Fin n,
      201 * Real.sqrt (n * Real.log n) < ((G.neighborSet v).ncard : ℝ))
    (hcod_inl : ∀ u v : Fin n, u ≠ v →
      (G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).Nonempty)
    (hcod_inr : ∀ u v : Fin n, u ≠ v →
      (G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).Nonempty)
    {ω : ℝ} (hω : 400 ≤ ω)
    (hexp_inl : ∀ x' : Fin n, ∀ S : Finset (Fin n),
      x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
      (S.card : ℝ) * Real.log n * ω ≤
        ((⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ))
    (hexp_inr : ∀ y' : Fin n, ∀ T : Finset (Fin n),
      y' ∉ T → 1 ≤ T.card → (T.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
      (T.card : ℝ) * Real.log n * ω ≤
        ((⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard : ℝ))
    (hbig : ∀ X Y : Finset (Fin n),
      100 * Real.sqrt (n * Real.log n) ≤ (X.card : ℝ) →
      100 * Real.sqrt (n * Real.log n) ≤ (Y.card : ℝ) →
      ∃ D : (inducedBipartiteGraph G X Y).ConnectedComponent,
        ((D.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) ≤ Real.sqrt (n * Real.log n))
    (C : G.EdgeLabeling Bool) :
    HasMonochromaticCover G C 3 := by
  classical
  obtain ⟨G', C', comp', hcov', hbip', hdeg', hcod_inl', hcod_inr',
      hexp_inl', hexp_inr', hbig', hcol', hA₁', hside'⟩ :=
    exists_balanced_large_component hn hn_size hbip hdeg hcod_inl hcod_inr
      hexp_inl hexp_inr hbig C
  rw [← hcov']
  let r : ℝ := Real.sqrt (n * Real.log n)
  let A₁' := leftSide comp'
  let B₁' := rightSide comp'
  let A₁'c := Finset.univ \ A₁'
  let B₁'c := Finset.univ \ B₁'
  by_cases hA : (A₁'c.card : ℝ) < 200 * r
  · by_cases hB : (B₁'c.card : ℝ) < 200 * r
    · exact exists_three_cover_of_small_complement hn hbip' hω hcod_inl' hcod_inr'
        hexp_inl' hexp_inr' comp' hA hB
    · push Not at hB
      have hA₁'_ge : 100 * r ≤ (A₁'.card : ℝ) := by linarith
      let Gs := swapBipartiteGraph G'
      let Cs := swapEdgeLabeling C'
      let φ := Equiv.sumComm (Fin n) (Fin n)
      let comps : MonochromaticComponent Cs := swapComponent comp'
      have hcomps_col : comps.1 = true := by simp [comps, hcol']
      have hLs : leftSide comps = B₁' := leftSide_swapComponent comp'
      have hRs : rightSide comps = A₁' := rightSide_swapComponent comp'
      have hs_cod_inr : ∀ u v : Fin n, u ≠ v →
          (Gs.neighborSet (Sum.inr u) ∩ Gs.neighborSet (Sum.inr v)).Nonempty := by
        intro u v huv
        obtain ⟨w, hw1, hw2⟩ := hcod_inl' u v huv
        refine ⟨φ.symm w, ?_, ?_⟩
        · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
          simpa [φ] using hw1
        · rw [SimpleGraph.mem_neighborSet, swapBipartiteGraph_adj]
          simpa [φ] using hw2
      rw [← hasMonochromaticCover_swap_iff G' C' 3]
      refine exists_three_cover_of_one_large_complement hn
        (le_completeBipartiteGraph_swap hbip')
        (fun v ↦ by rw [ncard_neighborSet_swap]; exact hdeg' _)
        hs_cod_inr (big_component_swap hbig') comps hcomps_col ?_ ?_ ?_
      · rw [hRs]; exact hA₁'_ge
      · rw [hLs]; exact hB
      · rw [hRs]; exact hA
  · push Not at hA
    by_cases hB : (B₁'c.card : ℝ) < 200 * r
    · have hB₁'_ge : 100 * r ≤ (B₁'.card : ℝ) := by
        have h1 : (A₁'.card : ℝ) ≤ (B₁'.card : ℝ) := by exact_mod_cast hside'
        linarith
      exact exists_three_cover_of_one_large_complement hn hbip' hdeg' hcod_inr' hbig'
        comp' hcol' hB₁'_ge hA hB
    · push Not at hB
      have hB₁' : (n : ℝ) / 2 - 100 * r ≤ (B₁'.card : ℝ) := by
        have h1 : (A₁'.card : ℝ) ≤ (B₁'.card : ℝ) := by exact_mod_cast hside'
        linarith
      exact exists_three_cover_of_both_large_complements hn hn_size hbip' hdeg'
        hcod_inl' hcod_inr' hω hexp_inl' hexp_inr' hbig' comp' hcol' hA₁' hB₁' hA hB

private lemma eventually_sqrt_n_log_le_div {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, K * Real.sqrt (n * Real.log n) ≤ (n : ℝ) := by
  have hlog_le : ∀ n : ℕ, 3 ≤ n → Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hrpow : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos _)
    rw [Real.log_rpow hn_pos] at hrpow
    linarith
  obtain ⟨N, hN⟩ := exists_nat_ge ((4 * K ^ 2) ^ 4)
  filter_upwards [eventually_ge_atTop (max 3 N)] with n hn
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpow : (4 * K ^ 2) ^ 4 ≤ (n : ℝ) := le_trans hN (by exact_mod_cast hnN)
  have hrpow14 : 4 * K ^ 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc 4 * K ^ 2
        = ((4 * K ^ 2) ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast (4 * K ^ 2) 4, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hsq : K ^ 2 * ((n : ℝ) * Real.log n) ≤ (n : ℝ) ^ 2 := by
    have hr1 : 4 * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) / K ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have h14 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        have hle : (n : ℝ) ^ ((1 / 4 : ℝ) + (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        simpa using hle
      have h1 : 4 * K ^ 2 * (n : ℝ) ^ (1 / 4 : ℝ) ≤
          (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hrpow14 (Real.rpow_nonneg hn_pos.le _)
      have h2 : 4 * K ^ 2 * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := h1.trans h14
      rw [le_div_iff₀ (sq_pos_of_pos hK)]
      linarith
    have hlog_div : Real.log n ≤ (n : ℝ) / K ^ 2 := (hlog_le n hn3).trans hr1
    have hK2 : K ^ 2 * Real.log n ≤ (n : ℝ) := (le_div_iff₀' (sq_pos_of_pos hK)).mp hlog_div
    nlinarith
  calc K * Real.sqrt (n * Real.log n)
      = Real.sqrt (K ^ 2) * Real.sqrt (n * Real.log n) := by rw [Real.sqrt_sq hK.le]
    _ = Real.sqrt (K ^ 2 * (n * Real.log n)) := (Real.sqrt_mul (sq_nonneg K) _).symm
    _ ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (n : ℝ) := Real.sqrt_sq hn_pos.le

/-- **Three-component monochromatic cover threshold**: if $p(n) \gg \sqrt{\log n / n}$ and
$G \sim G(n, n, p(n))$, then asymptotically almost surely every red--blue edge-colouring of $G$
admits a cover of its vertex set by at most three monochromatic connected components. -/
theorem three_component_bipartite {p : ℕ → unitInterval}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) / Real.sqrt (Real.log n / n))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real
        {G : SimpleGraph (Fin n ⊕ Fin n) |
          ∀ C : G.EdgeLabeling Bool, HasMonochromaticCover G C 3})
      Filter.atTop (nhds 1) := by
  classical
  let E_bip : (n : ℕ) → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n ⊕ Fin n) | G ≤ completeBipartiteGraph (Fin n) (Fin n)}
  let E_deg : (n : ℕ) → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun n ↦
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
  let E_exp : (n : ℕ) → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n ⊕ Fin n) |
      (∀ x' : Fin n, ∀ S : Finset (Fin n),
        x' ∉ S → 1 ≤ S.card → (S.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
        (S.card : ℝ) * Real.log n * lognExpandRate p n ≤
          ((⋃ x ∈ S, G.neighborSet (Sum.inl x') ∩ G.neighborSet (Sum.inl x)).ncard : ℝ)) ∧
      (∀ y' : Fin n, ∀ T : Finset (Fin n),
        y' ∉ T → 1 ≤ T.card → (T.card : ℝ) ≤ Real.sqrt (n / Real.log n) →
        (T.card : ℝ) * Real.log n * lognExpandRate p n ≤
          ((⋃ y ∈ T, G.neighborSet (Sum.inr y') ∩ G.neighborSet (Sum.inr y)).ncard : ℝ))}
  let E_big : (n : ℕ) → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n ⊕ Fin n) |
      ∀ X Y : Finset (Fin n),
        100 * (1 : ℝ) * Real.sqrt (n * Real.log n) ≤ (X.card : ℝ) →
        100 * (1 : ℝ) * Real.sqrt (n * Real.log n) ≤ (Y.card : ℝ) →
        ∃ C : (inducedBipartiteGraph G X Y).ConnectedComponent,
          ((C.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) ≤ (1 : ℝ) * Real.sqrt (n * Real.log n)}
  let E_cover : (n : ℕ) → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n ⊕ Fin n) |
      ∀ C : G.EdgeLabeling Bool, HasMonochromaticCover G C 3}
  have h1 : Tendsto (fun n : ℕ ↦ (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_bip n)ᶜ)
      atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_bip n)ᶜ) =
        fun _ ↦ (0 : ℝ) := by
      funext n
      have : Finite (SimpleGraph (Fin n ⊕ Fin n)) := finite_simpleGraph_fin_sum n
      have hprob := prob_real_eq_one_sub_compl (bipartiteRandom (Fin n) (Fin n) (p n))
        (Set.toFinite (E_bip n)).measurableSet
      have h_one :=
        SimpleGraph.bipartiteRandom_real_le_completeBipartiteGraph (A := Fin n) (B := Fin n) (p n)
      linarith
    rw [heq]
    exact tendsto_const_nhds
  have h2 : Tendsto (fun n : ℕ ↦ (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_deg n)ᶜ)
      atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_deg n)ᶜ) =
        (fun n : ℕ ↦ 1 - (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_deg n)) := by
      funext n
      have : Finite (SimpleGraph (Fin n ⊕ Fin n)) := finite_simpleGraph_fin_sum n
      linarith [prob_real_eq_one_sub_compl (bipartiteRandom (Fin n) (Fin n) (p n))
        (Set.toFinite (E_deg n)).measurableSet]
    rw [heq]
    have hdeg_lim : Tendsto (fun n : ℕ ↦ (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_deg n))
        atTop (nhds 1) := degree_codegree hp
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdeg_lim
  have h3 : Tendsto (fun n : ℕ ↦ (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_exp n)ᶜ)
      atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_exp n)ᶜ) =
        (fun n : ℕ ↦ 1 - (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_exp n)) := by
      funext n
      have : Finite (SimpleGraph (Fin n ⊕ Fin n)) := finite_simpleGraph_fin_sum n
      linarith [prob_real_eq_one_sub_compl (bipartiteRandom (Fin n) (Fin n) (p n))
        (Set.toFinite (E_exp n)).measurableSet]
    rw [heq]
    have hexp_lim : Tendsto (fun n : ℕ ↦ (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_exp n))
        atTop (nhds 1) := logn_expanding_rate hp
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim
  have h4 : Tendsto (fun n : ℕ ↦ (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_big n)ᶜ)
      atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_big n)ᶜ) =
        (fun n : ℕ ↦ 1 - (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_big n)) := by
      funext n
      have : Finite (SimpleGraph (Fin n ⊕ Fin n)) := finite_simpleGraph_fin_sum n
      linarith [prob_real_eq_one_sub_compl (bipartiteRandom (Fin n) (Fin n) (p n))
        (Set.toFinite (E_big n)).measurableSet]
    rw [heq]
    have hbig_lim : Tendsto (fun n : ℕ ↦ (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_big n))
        atTop (nhds 1) := big_component (c₀ := 1) one_pos hp
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbig_lim
  have hsum_compl : Tendsto
      (fun n : ℕ ↦
        (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_bip n)ᶜ +
        (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_deg n)ᶜ +
        (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_exp n)ᶜ +
        (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_big n)ᶜ)
      atTop (nhds 0) := by
    simpa using ((h1.add h2).add h3).add h4
  have hcompl_cov : Tendsto
      (fun n : ℕ ↦ (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_cover n)ᶜ)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_compl
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 3,
      eventually_sqrt_n_log_le_div (by norm_num : (0 : ℝ) < 400),
      (tendsto_lognExpandRate_atTop hp).eventually_ge_atTop 400,
      hp.eventually_gt_atTop 402, hp.eventually_gt_atTop 0] with
      n hn hn_size hω hα402 hα0
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log n := zero_lt_one.trans (log_gt_one_of_three_le hn)
    have hsqrt_div_pos : 0 < Real.sqrt (Real.log n / n) := Real.sqrt_pos.mpr (by positivity)
    have hdeg_ev : 201 * Real.sqrt (n * Real.log n) < (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ)) := by
      have hp_gt : 402 * Real.sqrt (Real.log n / n) < (p n : ℝ) :=
        (lt_div_iff₀ hsqrt_div_pos).mp hα402
      have hsqrt_eq : (n : ℝ) * Real.sqrt (Real.log n / n) = Real.sqrt (n * Real.log n) := by
        rw [Real.sqrt_div hlog_pos.le, Real.sqrt_mul hn_pos.le]
        have hne : Real.sqrt (Real.log n) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
        field_simp
        rw [Real.sq_sqrt hn_pos.le]
      have hmul : (1 - (1 / 2 : ℝ)) * (n * (402 * Real.sqrt (Real.log n / n))) <
          (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ)) := by
        have h1 : n * (402 * Real.sqrt (Real.log n / n)) < n * (p n : ℝ) :=
          mul_lt_mul_of_pos_left hp_gt hn_pos
        linarith
      have hcalc : (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (402 * Real.sqrt (Real.log n / n))) =
          201 * Real.sqrt (n * Real.log n) := by
        calc (1 - (1 / 2 : ℝ)) * ((n : ℝ) * (402 * Real.sqrt (Real.log n / n)))
            = 201 * ((n : ℝ) * Real.sqrt (Real.log n / n)) := by ring
          _ = 201 * Real.sqrt (n * Real.log n) := by rw [hsqrt_eq]
      linarith
    have hcod_ev : 0 < (1 - (1 / 2 : ℝ)) * (n * (p n : ℝ) ^ 2) := by
      have hp_pos : 0 < (p n : ℝ) :=
        div_pos_iff.mp hα0 |>.elim (fun h ↦ h.1) (fun h ↦ absurd hsqrt_div_pos h.2.not_gt)
      positivity
    have hsub : E_bip n ∩ E_deg n ∩ E_exp n ∩ E_big n ⊆ E_cover n := by
      intro G ⟨⟨⟨hbipG, hdegG⟩, hexpG⟩, hbigG⟩ C
      refine hasMonochromaticCover_three_of_pseudorandom hn hn_size hbipG ?_ ?_ ?_ hω
        hexpG.1 hexpG.2 ?_ C
      · intro v
        exact hdeg_ev.trans_le (hdegG.1 v).1
      · intro u v huv
        have hpos : (0 : ℝ) <
            ((G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard : ℝ) :=
          hcod_ev.trans_le (hdegG.2.1 u v huv).1
        have hcard : 0 < (G.neighborSet (Sum.inl u) ∩ G.neighborSet (Sum.inl v)).ncard :=
          Nat.cast_pos.mp hpos
        exact Set.nonempty_of_ncard_ne_zero hcard.ne'
      · intro u v huv
        have hpos : (0 : ℝ) <
            ((G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).ncard : ℝ) :=
          hcod_ev.trans_le (hdegG.2.2 u v huv).1
        have hcard : 0 < (G.neighborSet (Sum.inr u) ∩ G.neighborSet (Sum.inr v)).ncard :=
          Nat.cast_pos.mp hpos
        exact Set.nonempty_of_ncard_ne_zero hcard.ne'
      · intro X Y hX hY
        simpa using hbigG X Y (by simpa using hX) (by simpa using hY)
    have hcompl_sub : (E_cover n)ᶜ ⊆ (E_bip n)ᶜ ∪ (E_deg n)ᶜ ∪ (E_exp n)ᶜ ∪ (E_big n)ᶜ := by
      intro G hG
      by_contra hmem
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hmem
      exact hG (hsub ⟨⟨⟨hmem.1.1.1, hmem.1.1.2⟩, hmem.1.2⟩, hmem.2⟩)
    let μ := SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)
    have hm0 : μ.real (E_cover n)ᶜ ≤
        μ.real ((E_bip n)ᶜ ∪ (E_deg n)ᶜ ∪ (E_exp n)ᶜ ∪ (E_big n)ᶜ) :=
      measureReal_mono hcompl_sub
    have hm1 := measureReal_union_le (μ := μ) ((E_bip n)ᶜ ∪ (E_deg n)ᶜ ∪ (E_exp n)ᶜ) (E_big n)ᶜ
    have hm2 := measureReal_union_le (μ := μ) ((E_bip n)ᶜ ∪ (E_deg n)ᶜ) (E_exp n)ᶜ
    have hm3 := measureReal_union_le (μ := μ) (E_bip n)ᶜ (E_deg n)ᶜ
    linarith
  have hcov_eq : (fun n : ℕ ↦ (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_cover n)) =
      (fun n : ℕ ↦ 1 - (bipartiteRandom (Fin n) (Fin n) (p n)).real (E_cover n)ᶜ) := by
    funext n
    have : Finite (SimpleGraph (Fin n ⊕ Fin n)) := finite_simpleGraph_fin_sum n
    exact prob_real_eq_one_sub_compl _ (Set.toFinite (E_cover n)).measurableSet
  rw [hcov_eq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_cov

end ThreeComponentCover

end Papers.arxiv_2609_17567
