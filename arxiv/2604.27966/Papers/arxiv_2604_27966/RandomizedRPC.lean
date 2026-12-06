module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Shiri Chechik, Keerti
   Choudhary, Sarel Cohen, Martin Schirneck, "Simpler and Improved Replacement Path Coverings",
   arXiv:2604.27966, https://arxiv.org/abs/2604.27966. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27966.Defs
public import Papers.arxiv_2604_27966.SamplingTreeProb
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

import Papers.arxiv_2604_27966.DeterministicRPC
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.Event
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Replacement Path Coverings (`arXiv:2604.27966`, Section 4)

This module formalizes the probabilistic analysis of randomized sampling-tree forests from
Section 4 of Bilò et al. (`arXiv:2604.27966`, `sec:rand-RPC`, `main.tex:1100-1225`):

- Elementary exponential lower bounds: the Motwani–Raghavan bound
  `(1 - t^2 / k) * exp (-t) ≤ (1 - t / k) ^ k` (`main.tex:1171-1173`) and the unconditional
  bound `exp (-f) ≤ (1 - f / (L + f)) ^ L`.
- The IID random sampling-tree forest `samplingForestPMF` (`Cslib.Probability.PMF.iid`).
- Exact single-pair and multi-pair failure probability upper bounds for both unmodified Algorithm 1
  (`queryForest`) and the early-stopping capped variant (`queryForestCapped M`), giving
  **Lemma 14** (`lem:correctness`, `main.tex:1159-1201`) for both edge failures and vertex failures
  (`main.tex:382`).
- Two compiling counterexamples documenting exact source discrepancies in Section 4 / Theorem 5:
  1. `counterexample_unmodified_alg1_empty_fault`: on `F = ∅`, unmodified Algorithm 1 reaches a
     leaf in every tree (`|𝒢_∅| = K` with probability `1`), refuting the w.h.p. `O(f e^f log n)`
     bound claimed for unmodified Algorithm 1 (`main.tex:1220-1225`) and motivating the
     early-stopping cap `queryForestCapped M`.
  2. `counterexample_theorem3_second_clause_small_L`: for `L = 2` and `f = o(log n)`,
     `(L / f)^f * n^{ε} → 0 < 1 ≤ coveringValue` for every `ε → 0`, showing that the second clause
     of Theorem 5 (`main.tex:386`) requires `f ≤ L` (or `max ((L / f)^f) 1 * n^{o(1)}`).

## Main definitions

* `Papers.arxiv_2604_27966.samplingForestPMF`: IID distribution over `K` sampling trees.
* `Papers.arxiv_2604_27966.toDetSamplingForest`: converts coin draws to deterministic trees.

## Main results

* `Papers.arxiv_2604_27966.motwani_raghavan_lower`: Motwani–Raghavan exponential lower bound.
* `Papers.arxiv_2604_27966.prob_forest_uncapped_fails_le`: single-pair uncapped failure bound.
* `Papers.arxiv_2604_27966.prob_forest_capped_fails_le`: single-pair capped failure bound.
* `Papers.arxiv_2604_27966.lemma_correctness_uncapped`: Lemma 14 (`lem:correctness`, uncapped).
* `Papers.arxiv_2604_27966.lemma_correctness_capped`: Lemma 14 (early-stopping capped, edge).
* `Papers.arxiv_2604_27966.lemma_correctness_vertex_capped`: Lemma 14 (capped, vertex failures).
* `Papers.arxiv_2604_27966.counterexample_unmodified_alg1_empty_fault`: refutation of unmodified
  Algorithm 1 query-size claim at `F = ∅`.
* `Papers.arxiv_2604_27966.counterexample_theorem3_second_clause_small_L`: refutation of literal
  `(L / f)^f n^{o(1)}` bound for `L < f`.
-/

public section

namespace Papers.arxiv_2604_27966

open scoped NNReal
open Filter Topology
open Cslib.Probability

/-! ### Elementary Exponential Lower Bounds (`main.tex:1171-1186`) -/

/-- **Motwani–Raghavan bound** (`main.tex:1171-1173`, Motwani & Raghavan 1995, p. 435):
for any integer `k ≥ 1` and real `0 ≤ t ≤ k`, `(1 - t^2 / k) * exp (-t) ≤ (1 - t / k) ^ k`. -/
theorem motwani_raghavan_lower {k : ℕ} {t : ℝ} (hk : 1 ≤ k) (ht0 : 0 ≤ t) (htk : t ≤ k) :
    (1 - t ^ 2 / (k : ℝ)) * Real.exp (-t) ≤ (1 - t / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set x : ℝ := t / (k : ℝ)
  have hx0 : 0 ≤ x := div_nonneg ht0 (le_of_lt hk_pos)
  have hx1 : x ≤ 1 := (div_le_one hk_pos).mpr htk
  have h1mx_nn : 0 ≤ 1 - x := by linarith
  have hstep : 1 - x ^ 2 ≤ (1 - x) * Real.exp x := by
    have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hmul : (1 - x) * (1 + x) ≤ (1 - x) * Real.exp x :=
      mul_le_mul_of_nonneg_left hexp h1mx_nn
    linarith [show (1 - x) * (1 + x) = 1 - x ^ 2 by ring]
  have h1mx2_nn : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hpow : (1 - x ^ 2) ^ k ≤ (1 - x) ^ k * Real.exp t := by
    calc (1 - x ^ 2) ^ k
        ≤ ((1 - x) * Real.exp x) ^ k := pow_le_pow_left₀ h1mx2_nn hstep k
      _ = (1 - x) ^ k * (Real.exp x) ^ k := mul_pow _ _ _
      _ = (1 - x) ^ k * Real.exp ((k : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = (1 - x) ^ k * Real.exp t := by
          congr 2; simp only [x]; field_simp [ne_of_gt hk_pos]
  have hbern : 1 - (k : ℝ) * x ^ 2 ≤ (1 - x ^ 2) ^ k :=
    one_sub_mul_le_one_sub_pow (sq_nonneg x) (by nlinarith) k
  have hkx2 : (k : ℝ) * x ^ 2 = t ^ 2 / (k : ℝ) := by
    simp only [x]; field_simp [ne_of_gt hk_pos]
  have hcomb : 1 - t ^ 2 / (k : ℝ) ≤ (1 - x) ^ k * Real.exp t := by
    rw [← hkx2]; exact hbern.trans hpow
  have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt (Real.exp_pos (-t)))
  have hcancel : (1 - x) ^ k * Real.exp t * Real.exp (-t) = (1 - x) ^ k := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rwa [hcancel] at hmul

/-- Unconditional path-retention bound: for any `L ≥ 1` and `f ≥ 0`,
`exp (-f) ≤ (1 - f / (L + f)) ^ L`. -/
theorem one_sub_div_add_pow_ge_exp_neg {L : ℕ} {f : ℝ} (hL : 1 ≤ L) (hf : 0 ≤ f) :
    Real.exp (-f) ≤ (1 - f / ((L : ℝ) + f)) ^ L := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hLf_pos : (0 : ℝ) < (L : ℝ) + f := by linarith
  have hbase_eq : 1 - f / ((L : ℝ) + f) = (1 + f / (L : ℝ))⁻¹ := by
    field_simp [ne_of_gt hL_pos, ne_of_gt hLf_pos]; ring
  have h1pf_le : (1 + f / (L : ℝ)) ^ L ≤ Real.exp f := by
    have h1 : 1 + f / (L : ℝ) ≤ Real.exp (f / (L : ℝ)) := by
      linarith [Real.add_one_le_exp (f / (L : ℝ))]
    calc (1 + f / (L : ℝ)) ^ L
        ≤ (Real.exp (f / (L : ℝ))) ^ L := pow_le_pow_left₀ (by positivity) h1 L
      _ = Real.exp ((L : ℝ) * (f / (L : ℝ))) := (Real.exp_nat_mul _ L).symm
      _ = Real.exp f := by congr 1; field_simp [ne_of_gt hL_pos]
  rw [hbase_eq, inv_pow, Real.exp_neg]
  exact inv_anti₀ (pow_pos (by positivity) L) h1pf_le

/-- Leaf-reaching per-level lower bound (`main.tex:1183-1185`):
if `0 ≤ p ≤ 1` and `1 ≤ α * p^f`, then `1 - exp (-1) ≤ 1 - (1 - p^f)^α`. -/
theorem one_sub_one_sub_pow_ge {p : ℝ} {f α : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα : (1 : ℝ) ≤ (α : ℝ) * p ^ f) :
    1 - Real.exp (-1) ≤ 1 - (1 - p ^ f) ^ α := by
  have hpf0 : 0 ≤ p ^ f := pow_nonneg hp0 f
  have hpf1 : p ^ f ≤ 1 := pow_le_one₀ hp0 hp1
  have h1 : (1 - p ^ f) ^ α ≤ Real.exp (-1) := by
    have hle : 1 - p ^ f ≤ Real.exp (-(p ^ f)) := by
      linarith [Real.add_one_le_exp (-(p ^ f))]
    calc (1 - p ^ f) ^ α
        ≤ (Real.exp (-(p ^ f))) ^ α := pow_le_pow_left₀ (by linarith) hle α
      _ = Real.exp ((α : ℝ) * (-(p ^ f))) := (Real.exp_nat_mul _ α).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-! ### Finite Union Bound & Forest IID Space -/

private theorem pmf_univ_toReal {Ω : Type*} (ν : PMF Ω) :
    (ν.toOuterMeasure Set.univ).toReal = 1 := by
  rw [PMF.toOuterMeasure_apply, Set.indicator_univ, ν.tsum_coe, ENNReal.toReal_one]

private theorem pmf_toOuterMeasure_toReal_biUnion_le {Ω ι : Type*} [Finite Ω]
    (ν : PMF Ω) (s : Finset ι) (E : ι → Set Ω) :
    (ν.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤
      ∑ i ∈ s, (ν.toOuterMeasure (E i)).toReal := by
  classical
  have := Fintype.ofFinite Ω
  rw [PMF.toOuterMeasure_toReal_eq_sum_ite]
  simp_rw [PMF.toOuterMeasure_toReal_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases hmem : ω ∈ ⋃ i ∈ s, E i
  · rw [ite_eq_left hmem, mul_one]
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨i₀, hi₀, hωi₀⟩ := hmem
    have hle := Finset.single_le_sum
      (f := fun i ↦ (ν ω).toReal * if ω ∈ E i then (1 : ℝ) else 0)
      (fun i _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) hi₀
    simpa [ite_eq_left hωi₀] using hle
  · rw [ite_eq_right hmem, mul_zero]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

/-- IID probability distribution over a forest of `K` independent height-`h`, branching-`α`
random sampling trees (`main.tex:674-689, 1105-1108`), built on `Cslib.Probability.PMF.iid`. -/
@[expose] noncomputable def samplingForestPMF (K α h : ℕ) (U : Type*) [Fintype U]
    (p : ℝ≥0) (hp : p ≤ 1) : PMF (Fin K → (TreeCoinIdx α h U → Bool)) :=
  PMF.iid (samplingTreePMF α h U p hp) K

/-- Convert a forest of coin assignments into a forest of deterministic sampling trees. -/
@[expose] noncomputable def toDetSamplingForest {K α h : ℕ} {U : Type*} [Fintype U]
    (Ω : Fin K → (TreeCoinIdx α h U → Bool)) : Fin K → DetSamplingTree U α h :=
  fun i ↦ toDetSamplingTree (Ω i)

/-! ### Single-Pair Failure Bounds (Uncapped and Capped Algorithm 1) -/

/-- Single-pair failure probability of uncapped Algorithm 1 across `K` independent sampling trees:
`Pr[∀ A ∈ queryForest F, ¬ Disjoint P A] ≤ (1 - q_single)^K`. -/
theorem prob_forest_uncapped_fails_le {K α h f L : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ≥0) (hp : p ≤ 1) (P F : Finset U) (hdisj : Disjoint P F)
    (hF : F.card ≤ f) (hP : P.card ≤ L) :
    let q_single := (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ L
    ((samplingForestPMF K α h U p hp).toOuterMeasure
      {Ω | ∀ A ∈ DetSamplingTree.queryForest (toDetSamplingForest Ω) F, ¬ Disjoint P A}).toReal ≤
      (1 - q_single) ^ K := by
  intro q_single
  let failTree : Set (TreeCoinIdx α h U → Bool) :=
    {ω | ¬ ∃ A, (toDetSamplingTree (α := α) (h := h) ω).queryTree F = some A ∧ Disjoint P A}
  have heq : {Ω : Fin K → (TreeCoinIdx α h U → Bool) |
        ∀ A ∈ DetSamplingTree.queryForest (toDetSamplingForest Ω) F, ¬ Disjoint P A} =
      {Ω | ∀ i : Fin K, Ω i ∈ failTree} := by
    ext Ω
    simp only [Set.mem_ofPred_eq, DetSamplingTree.mem_queryForest_iff, toDetSamplingForest,
      failTree, not_exists, not_and]
    exact ⟨fun h i A hq ↦ h A ⟨i, hq⟩, fun h A ⟨i, hq⟩ ↦ h i A hq⟩
  rw [heq, samplingForestPMF, PMF.iid_eq_pi, PMF.toOuterMeasure_pi_forall, ENNReal.toReal_prod,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsingle : ((samplingTreePMF α h U p hp).toOuterMeasure failTree).toReal ≤ 1 - q_single := by
    have hadd := PMF.toOuterMeasure_toReal_add_compl (samplingTreePMF α h U p hp)
      {ω | ∃ A, (toDetSamplingTree (α := α) (h := h) ω).queryTree F = some A ∧ Disjoint P A}
    have hcompl : {ω : TreeCoinIdx α h U → Bool |
        ∃ A, (toDetSamplingTree (α := α) (h := h) ω).queryTree F = some A ∧ Disjoint P A}ᶜ =
        failTree := rfl
    have hjoint := lemma_parent_to_child_joint (α := α) (h := h) p hp P F hdisj hF hP
    rw [hcompl] at hadd
    linarith
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hsingle K

private theorem prob_leaf_and_not_disjoint {α h : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ≥0) (hp : p ≤ 1) (P F : Finset U) (hdisj : Disjoint P F) (leaf : TreeNode α h) :
    ((samplingTreePMF α h U p hp).toOuterMeasure
      {ω | queryLeafPath F ω = some leaf ∧ ¬ Disjoint P (nodeRemovedSet ω le_rfl leaf)}).toReal =
      ((samplingTreePMF α h U p hp).toOuterMeasure
        {ω | queryLeafPath F ω = some leaf}).toReal * (1 - (1 - (p : ℝ) ^ h) ^ P.card) := by
  let E_F : Set (TreeCoinIdx α h U → Bool) := {ω | queryLeafPath F ω = some leaf}
  let E_P : Set (TreeCoinIdx α h U → Bool) := {ω | ¬ Disjoint P (nodeRemovedSet ω le_rfl leaf)}
  have hdepF : DependsOn (· ∈ E_F) {c : TreeCoinIdx α h U | c.2 ∈ F} := by
    intro ω₁ ω₂ hEq
    exact propext (by simp only [Set.mem_ofPred_eq, E_F, queryLeafPath_dependsOn F hEq])
  have hdepP : DependsOn (· ∈ E_P) {c : TreeCoinIdx α h U | c.2 ∈ P} := by
    intro ω₁ ω₂ hEq
    exact propext (by
      simp only [Set.mem_ofPred_eq, E_P, Finset.disjoint_left, mem_nodeRemovedSet]
      refine not_congr (forall₂_congr fun u hu ↦ not_congr (forall_congr' fun k ↦ ?_))
      rw [hEq (pathCoinIdx le_rfl leaf k u) hu])
  have hcoord_disj : Disjoint {c : TreeCoinIdx α h U | c.2 ∈ F}
      {c : TreeCoinIdx α h U | c.2 ∈ P} :=
    Set.disjoint_left.mpr fun c hcF hcP ↦ Finset.disjoint_right.mp hdisj hcF hcP
  have hinter : {ω : TreeCoinIdx α h U → Bool |
      queryLeafPath F ω = some leaf ∧ ¬ Disjoint P (nodeRemovedSet ω le_rfl leaf)} = E_F ∩ E_P :=
    rfl
  rw [hinter, samplingTreePMF_inter_eq_mul p hp hcoord_disj hdepF hdepP]
  congr 1
  have hadd := PMF.toOuterMeasure_toReal_add_compl (samplingTreePMF α h U p hp)
    {ω | Disjoint P (nodeRemovedSet ω le_rfl leaf)}
  have hcompl : {ω : TreeCoinIdx α h U → Bool |
      Disjoint P (nodeRemovedSet ω le_rfl leaf)}ᶜ = E_P := rfl
  rw [hcompl, prob_disjoint_nodeRemovedSet p hp le_rfl leaf P] at hadd
  linarith

/-- Single-pair failure probability of early-stopping capped Algorithm 1 (`queryForestCapped M`)
across `K` independent sampling trees:
`Pr[∀ A ∈ queryForestCapped M F, ¬ Disjoint P A] ≤ (1 - q_single)^K + (1 - q_leaf)^M`. -/
theorem prob_forest_capped_fails_le {K α h f L : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ≥0) (hp : p ≤ 1) (M : ℕ) (P F : Finset U) (hdisj : Disjoint P F)
    (hF : F.card ≤ f) (hP : P.card ≤ L) :
    let q_single := (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ L
    let q_leaf := (1 - (p : ℝ) ^ h) ^ L
    ((samplingForestPMF K α h U p hp).toOuterMeasure
      {Ω | ∀ A ∈ DetSamplingTree.queryForestCapped M (toDetSamplingForest Ω) F,
        ¬ Disjoint P A}).toReal ≤
      (1 - q_single) ^ K + (1 - q_leaf) ^ M := by
  classical
  intro q_single q_leaf
  set ν := samplingForestPMF K α h U p hp
  let E_cap : Set (Fin K → (TreeCoinIdx α h U → Bool)) :=
    {Ω | ∀ A ∈ DetSamplingTree.queryForestCapped M (toDetSamplingForest Ω) F, ¬ Disjoint P A}
  let E_lt : Set (Fin K → (TreeCoinIdx α h U → Bool)) :=
    {Ω | (DetSamplingTree.queryForest (toDetSamplingForest Ω) F).length < M}
  let E_ge : Set (Fin K → (TreeCoinIdx α h U → Bool)) :=
    {Ω | M ≤ (DetSamplingTree.queryForest (toDetSamplingForest Ω) F).length}
  -- Split `E_cap` into `length < M` and `M ≤ length`
  have hsplit_sub : E_cap ⊆ (E_cap ∩ E_lt) ∪ (E_cap ∩ E_ge) := by
    intro Ω hΩ
    by_cases hlt : (DetSamplingTree.queryForest (toDetSamplingForest Ω) F).length < M
    · exact Or.inl ⟨hΩ, hlt⟩
    · exact Or.inr ⟨hΩ, le_of_not_gt hlt⟩
  have hsplit_le : (ν.toOuterMeasure E_cap).toReal ≤
      (ν.toOuterMeasure (E_cap ∩ E_lt)).toReal + (ν.toOuterMeasure (E_cap ∩ E_ge)).toReal := by
    have h1 := PMF.toOuterMeasure_toReal_mono ν hsplit_sub
    have h2 : (ν.toOuterMeasure ((E_cap ∩ E_lt) ∪ (E_cap ∩ E_ge))).toReal ≤
        (ν.toOuterMeasure (E_cap ∩ E_lt)).toReal + (ν.toOuterMeasure (E_cap ∩ E_ge)).toReal := by
      have hu : ((E_cap ∩ E_lt) ∪ (E_cap ∩ E_ge)) =
          ⋃ b ∈ ({false, true} : Finset Bool), if b then E_cap ∩ E_ge else E_cap ∩ E_lt := by
        ext Ω; simp [or_comm]
      rw [hu]
      simpa using pmf_toOuterMeasure_toReal_biUnion_le ν ({false, true} : Finset Bool)
        (fun b ↦ if b then E_cap ∩ E_ge else E_cap ∩ E_lt)
    exact h1.trans h2
  -- Part 1: on `E_cap ∩ E_lt`, `queryForestCapped M = queryForest`
  have hpart1 : (ν.toOuterMeasure (E_cap ∩ E_lt)).toReal ≤ (1 - q_single) ^ K := by
    have hsub : E_cap ∩ E_lt ⊆
        {Ω | ∀ A ∈ DetSamplingTree.queryForest (toDetSamplingForest Ω) F, ¬ Disjoint P A} := by
      rintro Ω ⟨hcap, hlt⟩ A hA
      have hcap_eq := DetSamplingTree.queryForestCapped_eq_queryForest_of_le M
        (toDetSamplingForest Ω) F (le_of_lt hlt)
      exact hcap A (hcap_eq ▸ hA)
    exact (PMF.toOuterMeasure_toReal_mono ν hsub).trans
      (prob_forest_uncapped_fails_le (K := K) (α := α) (h := h) p hp P F hdisj hF hP)
  -- Part 2: fiber decomposition over `Lmap : Fin K → Option (TreeNode α h)` on `E_cap ∩ E_ge`
  have hpart2 : (ν.toOuterMeasure (E_cap ∩ E_ge)).toReal ≤ (1 - q_leaf) ^ M := by
    let Fiber (Lmap : Fin K → Option (TreeNode α h)) : Set (Fin K → (TreeCoinIdx α h U → Bool)) :=
      {Ω | (fun i ↦ queryLeafPath F (Ω i)) = Lmap}
    let GoodMaps : Finset (Fin K → Option (TreeNode α h)) :=
      Finset.univ.filter (fun Lmap ↦
        M ≤ ((List.finRange K).filter (fun i ↦ (Lmap i).isSome)).length)
    have hge_eq : E_cap ∩ E_ge = ⋃ Lmap ∈ GoodMaps, (E_cap ∩ Fiber Lmap) := by
      ext Ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop,
        Finset.mem_filter, Finset.mem_univ, true_and, E_ge, GoodMaps, Fiber]
      have hlen_eq : (DetSamplingTree.queryForest (toDetSamplingForest Ω) F).length =
          ((List.finRange K).filter (fun i ↦ (queryLeafPath F (Ω i)).isSome)).length := by
        rw [DetSamplingTree.length_queryForest_eq_length_filter]
        congr 1; refine List.filter_congr fun i _ ↦ ?_
        simp [toDetSamplingForest, queryTree_toDetSamplingTree_eq]
      constructor
      · rintro ⟨hcap, hge⟩
        exact ⟨fun i ↦ queryLeafPath F (Ω i), hlen_eq ▸ hge, hcap, rfl⟩
      · rintro ⟨Lmap, hge, hcap, rfl⟩
        exact ⟨hcap, hlen_eq.symm ▸ hge⟩
    have hdisj_fib : ∀ L₁ ∈ GoodMaps, ∀ L₂ ∈ GoodMaps, L₁ ≠ L₂ →
        Disjoint (E_cap ∩ Fiber L₁) (E_cap ∩ Fiber L₂) := by
      intro L₁ _ L₂ _ hne
      rw [Set.disjoint_left]
      rintro Ω ⟨_, h1⟩ ⟨_, h2⟩
      exact hne (h1.symm.trans h2)
    have hdisj_fib_plain : ∀ L₁ ∈ GoodMaps, ∀ L₂ ∈ GoodMaps, L₁ ≠ L₂ →
        Disjoint (Fiber L₁) (Fiber L₂) := by
      intro L₁ _ L₂ _ hne
      rw [Set.disjoint_left]
      intro Ω h1 h2
      exact hne (h1.symm.trans h2)
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.coe_nonneg
    have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
    have hq_le : q_leaf ≤ (1 - (p : ℝ) ^ h) ^ P.card := by
      have h0 : 0 ≤ 1 - (p : ℝ) ^ h := by
        have : (p : ℝ) ^ h ≤ 1 := pow_le_one₀ hp0 hp1
        linarith
      have h1 : 1 - (p : ℝ) ^ h ≤ 1 := by nlinarith [pow_nonneg hp0 h]
      exact pow_le_pow_of_le_one h0 h1 hP
    have h1mq_nn : 0 ≤ 1 - q_leaf := by
      have h0 : 0 ≤ 1 - (p : ℝ) ^ h := by
        have : (p : ℝ) ^ h ≤ 1 := pow_le_one₀ hp0 hp1
        linarith
      have h1 : 1 - (p : ℝ) ^ h ≤ 1 := by nlinarith [pow_nonneg hp0 h]
      have : q_leaf ≤ 1 := pow_le_one₀ h0 h1
      linarith
    have hfiber_bound : ∀ Lmap ∈ GoodMaps,
        (ν.toOuterMeasure (E_cap ∩ Fiber Lmap)).toReal ≤
          (1 - q_leaf) ^ M * (ν.toOuterMeasure (Fiber Lmap)).toReal := by
      intro Lmap hLmap
      have hlen_ge : M ≤ ((List.finRange K).filter (fun i ↦ (Lmap i).isSome)).length :=
        (Finset.mem_filter.mp hLmap).2
      let sel : List (Fin K) := ((List.finRange K).filter (fun i ↦ (Lmap i).isSome)).take M
      have hsel_nodup : sel.Nodup :=
        ((List.nodup_finRange K).filter _).take
      have hsel_len : sel.length = M := List.length_take_of_le hlen_ge
      have hsel_card : sel.toFinset.card = M := by
        rw [List.toFinset_card_of_nodup hsel_nodup, hsel_len]
      let S_ev (i : Fin K) : Set (TreeCoinIdx α h U → Bool) :=
        if i ∈ sel then
          {ω | queryLeafPath F ω = Lmap i ∧
            ∀ leaf, Lmap i = some leaf → ¬ Disjoint P (nodeRemovedSet ω le_rfl leaf)}
        else
          {ω | queryLeafPath F ω = Lmap i}
      have hsub_prod : E_cap ∩ Fiber Lmap ⊆ {Ω | ∀ i : Fin K, Ω i ∈ S_ev i} := by
        rintro Ω ⟨hcap, hfib⟩ i
        have hqi : queryLeafPath F (Ω i) = Lmap i := congrFun hfib i
        by_cases hi : i ∈ sel
        · simp only [S_ev, ite_eq_left hi, Set.mem_ofPred_eq]
          refine ⟨hqi, fun leaf hleaf ↦ ?_⟩
          have htree_eq : (toDetSamplingForest Ω i).queryTree F =
              some (nodeRemovedSet (Ω i) le_rfl leaf) := by
            simp [toDetSamplingForest, queryTree_toDetSamplingTree_eq, hqi, hleaf]
          have hsel_eq : ((List.finRange K).filter
                (fun j ↦ ((toDetSamplingForest Ω j).queryTree F).isSome)).take M = sel := by
            simp only [sel]
            congr 1; refine List.filter_congr fun j _ ↦ ?_
            have hqj : queryLeafPath F (Ω j) = Lmap j := congrFun hfib j
            simp [toDetSamplingForest, queryTree_toDetSamplingTree_eq, hqj]
          have hmem_cap : nodeRemovedSet (Ω i) le_rfl leaf ∈
              DetSamplingTree.queryForestCapped M (toDetSamplingForest Ω) F :=
            DetSamplingTree.mem_queryForestCapped_of_mem_take_filter M
              (toDetSamplingForest Ω) F (hsel_eq.symm ▸ hi) htree_eq
          exact hcap _ hmem_cap
        · simp only [S_ev, ite_eq_right hi, Set.mem_ofPred_eq]
          exact hqi
      have hfactor_le : ∀ i : Fin K,
          ((samplingTreePMF α h U p hp).toOuterMeasure (S_ev i)).toReal ≤
            (if i ∈ sel.toFinset then (1 - q_leaf) else 1) *
              ((samplingTreePMF α h U p hp).toOuterMeasure
                {ω | queryLeafPath F ω = Lmap i}).toReal := by
        intro i
        by_cases hi : i ∈ sel
        · have hi_fs : i ∈ sel.toFinset := List.mem_toFinset.mpr hi
          have hfilt := List.mem_filter.mp (List.mem_of_mem_take hi)
          obtain ⟨leaf, hleaf⟩ := Option.isSome_iff_exists.mp hfilt.2
          have hSev_eq : S_ev i = {ω | queryLeafPath F ω = some leaf ∧
              ¬ Disjoint P (nodeRemovedSet ω le_rfl leaf)} := by
            ext ω
            simp only [S_ev, ite_eq_left hi, hleaf, Set.mem_ofPred_eq, Option.some.injEq,
              forall_eq']
          rw [hSev_eq, ite_eq_left hi_fs, hleaf,
            prob_leaf_and_not_disjoint p hp P F hdisj leaf, mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
        · have hi_fs : i ∉ sel.toFinset := fun h ↦ hi (List.mem_toFinset.mp h)
          simp only [S_ev, ite_eq_right hi, ite_eq_right hi_fs, one_mul, le_rfl]
      have hprod_ev : (ν.toOuterMeasure {Ω | ∀ i : Fin K, Ω i ∈ S_ev i}).toReal =
          ∏ i : Fin K, ((samplingTreePMF α h U p hp).toOuterMeasure (S_ev i)).toReal := by
        simp only [ν, samplingForestPMF, PMF.iid_eq_pi, PMF.toOuterMeasure_pi_forall,
          ENNReal.toReal_prod]
      have hprod_fib : (ν.toOuterMeasure (Fiber Lmap)).toReal =
          ∏ i : Fin K, ((samplingTreePMF α h U p hp).toOuterMeasure
            {ω | queryLeafPath F ω = Lmap i}).toReal := by
        have hfib_eq : Fiber Lmap =
            {Ω | ∀ i : Fin K, Ω i ∈ {ω | queryLeafPath F ω = Lmap i}} := by
          ext Ω; simp [Fiber, funext_iff]
        rw [hfib_eq]
        simp only [ν, samplingForestPMF, PMF.iid_eq_pi, PMF.toOuterMeasure_pi_forall,
          ENNReal.toReal_prod]
      have hprod_const : (∏ i : Fin K, if i ∈ sel.toFinset then (1 - q_leaf) else 1) =
          (1 - q_leaf) ^ M := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
          Finset.filter_mem_eq_inter, Finset.univ_inter, hsel_card]
      calc (ν.toOuterMeasure (E_cap ∩ Fiber Lmap)).toReal
          ≤ (ν.toOuterMeasure {Ω | ∀ i : Fin K, Ω i ∈ S_ev i}).toReal :=
            PMF.toOuterMeasure_toReal_mono ν hsub_prod
        _ = ∏ i : Fin K, ((samplingTreePMF α h U p hp).toOuterMeasure (S_ev i)).toReal := hprod_ev
        _ ≤ ∏ i : Fin K, (if i ∈ sel.toFinset then (1 - q_leaf) else 1) *
              ((samplingTreePMF α h U p hp).toOuterMeasure
                {ω | queryLeafPath F ω = Lmap i}).toReal :=
            Finset.prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) (fun i _ ↦ hfactor_le i)
        _ = (∏ i : Fin K, if i ∈ sel.toFinset then (1 - q_leaf) else 1) *
              (∏ i : Fin K, ((samplingTreePMF α h U p hp).toOuterMeasure
                {ω | queryLeafPath F ω = Lmap i}).toReal) := Finset.prod_mul_distrib
        _ = (1 - q_leaf) ^ M * (ν.toOuterMeasure (Fiber Lmap)).toReal := by
            rw [hprod_const, ← hprod_fib]
    have hsum_le_one : ∑ Lmap ∈ GoodMaps, (ν.toOuterMeasure (Fiber Lmap)).toReal ≤ 1 := by
      rw [← pmf_toOuterMeasure_toReal_biUnion ν GoodMaps Fiber hdisj_fib_plain]
      calc (ν.toOuterMeasure (⋃ Lmap ∈ GoodMaps, Fiber Lmap)).toReal
          ≤ (ν.toOuterMeasure Set.univ).toReal :=
            PMF.toOuterMeasure_toReal_mono ν (Set.subset_univ _)
        _ = 1 := pmf_univ_toReal ν
    calc (ν.toOuterMeasure (E_cap ∩ E_ge)).toReal
        = ∑ Lmap ∈ GoodMaps, (ν.toOuterMeasure (E_cap ∩ Fiber Lmap)).toReal := by
            rw [hge_eq, pmf_toOuterMeasure_toReal_biUnion ν GoodMaps _ hdisj_fib]
      _ ≤ ∑ Lmap ∈ GoodMaps, (1 - q_leaf) ^ M * (ν.toOuterMeasure (Fiber Lmap)).toReal :=
          Finset.sum_le_sum hfiber_bound
      _ = (1 - q_leaf) ^ M * ∑ Lmap ∈ GoodMaps, (ν.toOuterMeasure (Fiber Lmap)).toReal :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 - q_leaf) ^ M * 1 :=
          mul_le_mul_of_nonneg_left hsum_le_one (pow_nonneg h1mq_nn M)
      _ = (1 - q_leaf) ^ M := mul_one _
  linarith

/-! ### Multi-Pair Union Bounds & Lemma 14 (`lem:correctness`, `main.tex:1159-1201`) -/

/-- Union bound for uncapped Algorithm 1 over a finite collection `C` of valid pairs `(P, F)`. -/
theorem prob_forest_uncapped_covers_all_ge {K α h f L : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ≥0) (hp : p ≤ 1) (C : Finset (Finset U × Finset U))
    (hC : ∀ pf ∈ C, Disjoint pf.1 pf.2 ∧ pf.2.card ≤ f ∧ pf.1.card ≤ L) :
    let q_single := (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ L
    1 - (C.card : ℝ) * (1 - q_single) ^ K ≤
      ((samplingForestPMF K α h U p hp).toOuterMeasure
        {Ω | ∀ pf ∈ C, ∃ A ∈ DetSamplingTree.queryForest (toDetSamplingForest Ω) pf.2,
          Disjoint pf.1 A}).toReal := by
  intro q_single
  set ν := samplingForestPMF K α h U p hp
  let Good : Set (Fin K → (TreeCoinIdx α h U → Bool)) :=
    {Ω | ∀ pf ∈ C, ∃ A ∈ DetSamplingTree.queryForest (toDetSamplingForest Ω) pf.2, Disjoint pf.1 A}
  have hcompl : Goodᶜ = ⋃ pf ∈ C,
      {Ω | ∀ A ∈ DetSamplingTree.queryForest (toDetSamplingForest Ω) pf.2, ¬ Disjoint pf.1 A} := by
    ext Ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Good, not_forall, not_exists, not_and,
      Set.mem_iUnion, exists_prop]
  have hbad_le : (ν.toOuterMeasure Goodᶜ).toReal ≤ (C.card : ℝ) * (1 - q_single) ^ K := by
    rw [hcompl]
    calc (ν.toOuterMeasure (⋃ pf ∈ C, _)).toReal
        ≤ ∑ pf ∈ C, (ν.toOuterMeasure
            {Ω | ∀ A ∈ DetSamplingTree.queryForest (toDetSamplingForest Ω) pf.2,
              ¬ Disjoint pf.1 A}).toReal :=
          pmf_toOuterMeasure_toReal_biUnion_le ν C _
      _ ≤ ∑ _pf ∈ C, (1 - q_single) ^ K := Finset.sum_le_sum fun pf hpf ↦ by
          obtain ⟨hd, hF, hP⟩ := hC pf hpf
          exact prob_forest_uncapped_fails_le p hp pf.1 pf.2 hd hF hP
      _ = (C.card : ℝ) * (1 - q_single) ^ K := by rw [Finset.sum_const, nsmul_eq_mul]
  have hadd := PMF.toOuterMeasure_toReal_add_compl ν Good
  linarith

/-- Union bound for early-stopping capped Algorithm 1 (`queryForestCapped M`) over a finite
collection `C` of valid pairs `(P, F)`. -/
theorem prob_forest_capped_covers_all_ge {K α h f L : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (p : ℝ≥0) (hp : p ≤ 1) (M : ℕ) (C : Finset (Finset U × Finset U))
    (hC : ∀ pf ∈ C, Disjoint pf.1 pf.2 ∧ pf.2.card ≤ f ∧ pf.1.card ≤ L) :
    let q_single := (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ L
    let q_leaf := (1 - (p : ℝ) ^ h) ^ L
    1 - (C.card : ℝ) * ((1 - q_single) ^ K + (1 - q_leaf) ^ M) ≤
      ((samplingForestPMF K α h U p hp).toOuterMeasure
        {Ω | ∀ pf ∈ C, ∃ A ∈ DetSamplingTree.queryForestCapped M (toDetSamplingForest Ω) pf.2,
          Disjoint pf.1 A}).toReal := by
  intro q_single q_leaf
  set ν := samplingForestPMF K α h U p hp
  let Good : Set (Fin K → (TreeCoinIdx α h U → Bool)) :=
    {Ω | ∀ pf ∈ C, ∃ A ∈ DetSamplingTree.queryForestCapped M (toDetSamplingForest Ω) pf.2,
      Disjoint pf.1 A}
  have hcompl : Goodᶜ = ⋃ pf ∈ C,
      {Ω | ∀ A ∈ DetSamplingTree.queryForestCapped M (toDetSamplingForest Ω) pf.2,
        ¬ Disjoint pf.1 A} := by
    ext Ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Good, not_forall, not_exists, not_and,
      Set.mem_iUnion, exists_prop]
  have hbad_le : (ν.toOuterMeasure Goodᶜ).toReal ≤
      (C.card : ℝ) * ((1 - q_single) ^ K + (1 - q_leaf) ^ M) := by
    rw [hcompl]
    calc (ν.toOuterMeasure (⋃ pf ∈ C, _)).toReal
        ≤ ∑ pf ∈ C, (ν.toOuterMeasure
            {Ω | ∀ A ∈ DetSamplingTree.queryForestCapped M (toDetSamplingForest Ω) pf.2,
              ¬ Disjoint pf.1 A}).toReal :=
          pmf_toOuterMeasure_toReal_biUnion_le ν C _
      _ ≤ ∑ _pf ∈ C, ((1 - q_single) ^ K + (1 - q_leaf) ^ M) := Finset.sum_le_sum fun pf hpf ↦ by
          obtain ⟨hd, hF, hP⟩ := hC pf hpf
          exact prob_forest_capped_fails_le p hp M pf.1 pf.2 hd hF hP
      _ = (C.card : ℝ) * ((1 - q_single) ^ K + (1 - q_leaf) ^ M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hadd := PMF.toOuterMeasure_toReal_add_compl ν Good
  linarith

private theorem exp_neg_mul_le_inv_rpow {q : ℝ} {K : ℕ} {B : ℝ} (hq1 : q ≤ 1)
    (hB : 0 < B) (hK : Real.log B ≤ (K : ℝ) * q) :
    (1 - q) ^ K ≤ B⁻¹ := by
  have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  calc (1 - q) ^ K
      ≤ (Real.exp (-q)) ^ K := pow_le_pow_left₀ (by linarith) h1 K
    _ = Real.exp (-((K : ℝ) * q)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log B) := Real.exp_le_exp.mpr (by linarith)
    _ = B⁻¹ := by rw [Real.exp_neg, Real.exp_log hB]

private theorem edge_candidate_pairs_exists {V : Type} [Fintype V]
    (W : WeightedDigraph V) {L f L₀ : ℕ}
    (hn : 2 ≤ Fintype.card V) (hLmin : min L (Fintype.card V - 1) ≤ L₀) :
    ∃ Cset : Finset (Finset (V × V) × Finset (V × V)),
      (∀ pf ∈ Cset, Disjoint pf.1 pf.2 ∧ pf.2.card ≤ f ∧ pf.1.card ≤ L₀) ∧
      (Cset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ (3 * f + 2) ∧
      (∀ (Q : Finset (V × V) → List (Finset (V × V))),
        (∀ pf ∈ Cset, ∃ A ∈ Q pf.2, Disjoint pf.1 A) →
        ∀ F : Finset (V × V), (∀ e ∈ F, W.graph.Adj e.1 e.2) → F.card ≤ f →
          ∀ s t : V, HasHopShortReplacementPath W L (F : Set (V × V)) s t →
            ∃ A ∈ Q F, HasShortestReplacementPathIn W (DetSamplingTree.subgraphOfRemoved W A) L
              (F : Set (V × V)) s t) := by
  classical
  set n := Fintype.card V
  set L' := min L (n - 1)
  let validTriples : Finset ((V × V) × Finset (V × V)) :=
    (Finset.univ : Finset (V × V)).product
      ((Finset.univ : Finset (Finset (V × V))).filter (fun F ↦
        (∀ e ∈ F, W.graph.Adj e.1 e.2) ∧ F.card ≤ f))
  let activeTriples := validTriples.filter (fun stF ↦
    HasHopShortReplacementPath W L' (stF.2 : Set (V × V)) stF.1.1 stF.1.2)
  let pickPair (stF : (V × V) × Finset (V × V)) : Finset (V × V) × Finset (V × V) :=
    if hsp : HasHopShortReplacementPath W L' (stF.2 : Set (V × V)) stF.1.1 stF.1.2 then
      ((Classical.choose hsp).edges.toFinset, stF.2)
    else (∅, stF.2)
  let Cset : Finset (Finset (V × V) × Finset (V × V)) := activeTriples.image pickPair
  refine ⟨Cset, ?_, ?_, ?_⟩
  · intro pf hpf
    obtain ⟨stF, hstF, rfl⟩ := Finset.mem_image.mp hpf
    obtain ⟨hvt, hsp⟩ := Finset.mem_filter.mp hstF
    have hFcard : stF.2.card ≤ f := (Finset.mem_filter.mp (Finset.mem_product.mp hvt).2).2.2
    simp only [pickPair, dite_eq_left hsp]
    set pa := Classical.choose hsp
    have hpa := Classical.choose_spec hsp
    refine ⟨Finset.disjoint_left.mpr fun e heP heF ↦
      (pa.adj_of_mem_edges (List.mem_toFinset.mp heP)).2 heF, hFcard, ?_⟩
    calc pa.edges.toFinset.card ≤ pa.edges.length := List.toFinset_card_le _
      _ = pa.length := Walk.length_edges pa
      _ ≤ L' := hpa.2
      _ ≤ L₀ := hLmin
  · have h1 : Cset.card ≤ n ^ 2 * (n ^ 2 + 1) ^ f := by
      calc Cset.card ≤ activeTriples.card := Finset.card_image_le
        _ ≤ validTriples.card := Finset.card_filter_le _ _
        _ = (Finset.univ : Finset (V × V)).card *
              ((Finset.univ : Finset (Finset (V × V))).filter
                (fun F ↦ (∀ e ∈ F, W.graph.Adj e.1 e.2) ∧ F.card ≤ f)).card :=
            Finset.card_product _ _
        _ ≤ n ^ 2 *
              ((Finset.univ : Finset (Finset (V × V))).filter (fun F ↦ F.card ≤ f)).card := by
            apply Nat.mul_le_mul
            · simp [n, sq]
            · exact Finset.card_le_card (fun F hF ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.2⟩)
        _ ≤ n ^ 2 * (n ^ 2 + 1) ^ f := by
            apply Nat.mul_le_mul_left
            simpa [n, sq] using card_finset_le_pow (U := V × V) f
    have hn2_le : n ^ 2 + 1 ≤ n ^ 3 := by
      have : n ^ 2 * 2 ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn
      have : 1 ≤ n ^ 2 := by nlinarith
      nlinarith
    have hnat : Cset.card ≤ n ^ (3 * f + 2) := by
      calc Cset.card ≤ n ^ 2 * (n ^ 2 + 1) ^ f := h1
        _ ≤ n ^ 2 * (n ^ 3) ^ f := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn2_le f)
        _ = n ^ (3 * f + 2) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    exact_mod_cast hnat
  · intro Q hQ F hFadj hFcard s t hsp
    have hsp' : HasHopShortReplacementPath W L' (F : Set (V × V)) s t :=
      (hasHopShortReplacementPath_min_card W L (F : Set (V × V)) s t).mp hsp
    have hmem_act : ((s, t), F) ∈ activeTriples :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFadj, hFcard⟩⟩, hsp'⟩
    obtain ⟨A, hA_mem, hdisj⟩ := hQ (pickPair ((s, t), F)) (Finset.mem_image_of_mem _ hmem_act)
    simp only [pickPair, dite_eq_left hsp'] at hA_mem hdisj
    refine ⟨A, hA_mem, Classical.choose hsp', (Classical.choose_spec hsp').1,
      (Classical.choose_spec hsp').2.trans (Nat.min_le_left _ _), fun e he ↦ ?_⟩
    exact ⟨((Classical.choose hsp').adj_of_mem_edges he).1,
      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr he)⟩

private theorem vertex_candidate_pairs_exists {V : Type} [Fintype V]
    (W : WeightedDigraph V) {L f L₁ : ℕ}
    (hn : 2 ≤ Fintype.card V) (hLmin : min L (Fintype.card V - 1) + 1 ≤ L₁) :
    ∃ Cset : Finset (Finset V × Finset V),
      (∀ pf ∈ Cset, Disjoint pf.1 pf.2 ∧ pf.2.card ≤ f ∧ pf.1.card ≤ L₁) ∧
      (Cset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ (3 * f + 2) ∧
      (∀ (Q : Finset V → List (Finset V)),
        (∀ pf ∈ Cset, ∃ A ∈ Q pf.2, Disjoint pf.1 A) →
        ∀ F : Finset V, F.card ≤ f →
          ∀ s t : V, HasVertexHopShortReplacementPath W L (F : Set V) s t →
            ∃ A ∈ Q F, HasVertexShortestReplacementPathIn W
              (DetSamplingTree.subgraphOfRemovedVertices W A) L (F : Set V) s t) := by
  classical
  set n := Fintype.card V
  set L' := min L (n - 1)
  let validTriples : Finset ((V × V) × Finset V) :=
    (Finset.univ : Finset (V × V)).product
      ((Finset.univ : Finset (Finset V)).filter (fun F ↦ F.card ≤ f))
  let activeTriples := validTriples.filter (fun stF ↦
    HasVertexHopShortReplacementPath W L' (stF.2 : Set V) stF.1.1 stF.1.2)
  let pickPair (stF : (V × V) × Finset V) : Finset V × Finset V :=
    if hsp : HasVertexHopShortReplacementPath W L' (stF.2 : Set V) stF.1.1 stF.1.2 then
      ((Classical.choose hsp.2.2).support.toFinset, stF.2)
    else (∅, stF.2)
  let Cset : Finset (Finset V × Finset V) := activeTriples.image pickPair
  refine ⟨Cset, ?_, ?_, ?_⟩
  · intro pf hpf
    obtain ⟨stF, hstF, rfl⟩ := Finset.mem_image.mp hpf
    obtain ⟨hvt, hsp⟩ := Finset.mem_filter.mp hstF
    have hFcard : stF.2.card ≤ f := (Finset.mem_filter.mp (Finset.mem_product.mp hvt).2).2
    simp only [pickPair, dite_eq_left hsp]
    set pa := Classical.choose hsp.2.2
    have hpa := Classical.choose_spec hsp.2.2
    refine ⟨?_, hFcard, ?_⟩
    · refine Finset.disjoint_left.mpr fun v hvP hvF ↦ ?_
      have hv_sup : v ∈ pa.support := List.mem_toFinset.mp hvP
      have hall : ∀ {a b : V} (q : Walk (W.deleteVertices (stF.2 : Set V)).graph a b),
          a ∉ (stF.2 : Set V) → ∀ w ∈ q.support, w ∉ (stF.2 : Set V) := by
        intro a b q
        induction q with
        | nil =>
          intro ha w hw
          simp only [Walk.support_nil, List.mem_singleton] at hw
          exact hw ▸ ha
        | cons h1 q' ih =>
          intro ha w hw
          rcases List.mem_cons.mp hw with rfl | htail
          · exact ha
          · exact ih h1.2.2 w htail
      exact hall pa hsp.1 v hv_sup hvF
    · calc pa.support.toFinset.card ≤ pa.support.length := List.toFinset_card_le _
        _ = pa.length + 1 := Walk.length_support pa
        _ ≤ L' + 1 := Nat.add_le_add_right hpa.2 1
        _ ≤ L₁ := hLmin
  · have h1 : Cset.card ≤ n ^ 2 * (n + 1) ^ f := by
      calc Cset.card ≤ activeTriples.card := Finset.card_image_le
        _ ≤ validTriples.card := Finset.card_filter_le _ _
        _ = (Finset.univ : Finset (V × V)).card *
              ((Finset.univ : Finset (Finset V)).filter (fun F ↦ F.card ≤ f)).card :=
            Finset.card_product _ _
        _ ≤ n ^ 2 * (n + 1) ^ f := by
            apply Nat.mul_le_mul
            · simp [n, sq]
            · simpa [n] using card_finset_le_pow (U := V) f
    have hn_le : n + 1 ≤ n ^ 3 := by
      have : 1 ≤ n := by omega
      nlinarith
    have hnat : Cset.card ≤ n ^ (3 * f + 2) := by
      calc Cset.card ≤ n ^ 2 * (n + 1) ^ f := h1
        _ ≤ n ^ 2 * (n ^ 3) ^ f := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_le f)
        _ = n ^ (3 * f + 2) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    exact_mod_cast hnat
  · intro Q hQ F hFcard s t hsp
    have hsp' : HasVertexHopShortReplacementPath W L' (F : Set V) s t :=
      (hasVertexHopShortReplacementPath_min_card W L (F : Set V) s t).mp hsp
    have hmem_act : ((s, t), F) ∈ activeTriples :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFcard⟩⟩, hsp'⟩
    obtain ⟨A, hA_mem, hdisj⟩ := hQ (pickPair ((s, t), F)) (Finset.mem_image_of_mem _ hmem_act)
    simp only [pickPair, dite_eq_left hsp'] at hA_mem hdisj
    set pa := Classical.choose hsp'.2.2
    have hpa := Classical.choose_spec hsp'.2.2
    refine ⟨A, hA_mem, hsp.1, hsp.2.1, pa, hpa.1, hpa.2.trans (Nat.min_le_left _ _),
      fun e he ↦ ?_⟩
    have hadj := pa.adj_of_mem_edges he
    have hsup := pa.mem_support_of_mem_edges he
    exact ⟨hadj.1, Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hsup.1),
      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hsup.2)⟩

/-- Constant `C = e / (e - 1)` appearing in Section 4 (`main.tex:1187`). -/
@[expose] noncomputable def sec4ConstC : ℝ := Real.exp 1 / (Real.exp 1 - 1)

theorem sec4ConstC_pos : 0 < sec4ConstC := by
  unfold sec4ConstC
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  exact div_pos (Real.exp_pos 1) (by linarith)

theorem one_le_sec4ConstC : (1 : ℝ) ≤ sec4ConstC := by
  unfold sec4ConstC
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [one_le_div (by linarith)]
  linarith

theorem sec4ConstC_le_two : sec4ConstC ≤ 2 := by
  unfold sec4ConstC
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem sec4ConstC_inv : sec4ConstC⁻¹ = 1 - Real.exp (-1) := by
  unfold sec4ConstC
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [inv_div, Real.exp_neg]
  field_simp [ne_of_gt (Real.exp_pos 1)]

/-- **Lemma 14 (Uncapped Algorithm 1, exact Section 4 parameters)** (`lem:correctness`,
`main.tex:1159-1201`): under `2 * f^2 ≤ L₀` with `L₀ ≥ min L (n - 1)`, `p = (f / L₀)^(1/h)`,
`α = ⌈(L₀ / f)^(f/h)⌉`, and `K = ⌈2 * exp f * C^h * (3 * f + 2 + γ) * log n⌉`, unmodified
Algorithm 1 covers every `(s, t, F)` with `|F| ≤ f` and `|E(P(s,t,F))| ≤ L` with probability
at least `1 - n^(-γ)`. -/
theorem lemma_correctness_uncapped {V : Type} [Fintype V] [DecidableEq V]
    (W : WeightedDigraph V) {L f L₀ h : ℕ} {γ : ℝ}
    (hn : 2 ≤ Fintype.card V) (hf : 1 ≤ f) (h2f2 : 2 * f ^ 2 ≤ L₀)
    (hLmin : min L (Fintype.card V - 1) ≤ L₀) (hh : 1 ≤ h) :
    let n : ℕ := Fintype.card V
    let pReal : ℝ := ((f : ℝ) / (L₀ : ℝ)) ^ ((1 : ℝ) / (h : ℝ))
    let p : ℝ≥0 := ⟨pReal, Real.rpow_nonneg (by positivity) _⟩
    have hp : p ≤ 1 := by
      change ((f : ℝ) / (L₀ : ℝ)) ^ ((1 : ℝ) / (h : ℝ)) ≤ 1
      have hL₀_ge_f : (f : ℝ) ≤ (L₀ : ℝ) := by
        have : f ≤ L₀ := by nlinarith
        exact_mod_cast this
      have hL₀_pos : (0 : ℝ) < (L₀ : ℝ) := by
        have : 1 ≤ L₀ := by nlinarith
        exact_mod_cast this
      exact Real.rpow_le_one (by positivity) ((div_le_one hL₀_pos).mpr hL₀_ge_f) (by positivity)
    let α : ℕ := Nat.ceil (((L₀ : ℝ) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ)))
    let K : ℕ := Nat.ceil (2 * Real.exp (f : ℝ) * sec4ConstC ^ h *
      ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ)))
    1 - (n : ℝ) ^ (-γ) ≤
      ((samplingForestPMF K α h (V × V) p hp).toOuterMeasure
        {Ω | ∀ F : Finset (V × V), (∀ e ∈ F, W.graph.Adj e.1 e.2) → F.card ≤ f →
          ∀ s t : V, HasHopShortReplacementPath W L (F : Set (V × V)) s t →
            ∃ A ∈ DetSamplingTree.queryForest (toDetSamplingForest Ω) F,
              HasShortestReplacementPathIn W (DetSamplingTree.subgraphOfRemoved W A) L
                (F : Set (V × V)) s t}).toReal := by
  classical
  intro n pReal p hp α K
  have hL₀_pos : (0 : ℝ) < (L₀ : ℝ) := by
    have : 1 ≤ L₀ := by nlinarith
    exact_mod_cast this
  have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨Cset, hCset_valid, hCset_card, hCset_covers⟩ :=
    edge_candidate_pairs_exists W (L := L) (f := f) (L₀ := L₀) hn hLmin
  -- Compute `p^h = f / L₀` and `1 ≤ α * p^f`
  have hph : (p : ℝ) ^ h = (f : ℝ) / (L₀ : ℝ) := by
    change (((f : ℝ) / (L₀ : ℝ)) ^ ((1 : ℝ) / (h : ℝ))) ^ h = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hhne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (1 : ℝ) / (h : ℝ) * (h : ℝ) = 1 by field_simp, Real.rpow_one]
  have hα_pf : (1 : ℝ) ≤ (α : ℝ) * (p : ℝ) ^ f := by
    have hpf : (p : ℝ) ^ f = (((L₀ : ℝ) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ)))⁻¹ := by
      change (((f : ℝ) / (L₀ : ℝ)) ^ ((1 : ℝ) / (h : ℝ))) ^ f = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 : ℝ) / (h : ℝ) * (f : ℝ) = (f : ℝ) / (h : ℝ) by ring,
        ← Real.inv_rpow (by positivity), inv_div]
    rw [hpf]
    have hpos : (0 : ℝ) < ((L₀ : ℝ) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ)) := by positivity
    rw [← div_eq_mul_inv, one_le_div hpos]
    exact Nat.le_ceil _
  -- Lower bound `q_single ≥ 1 / (2 * exp f * C^h)`
  set q_single := (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ L₀
  have hq_ge : (2 * Real.exp (f : ℝ) * sec4ConstC ^ h)⁻¹ ≤ q_single := by
    have hpart1 : (sec4ConstC ^ h)⁻¹ ≤ (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h := by
      rw [← inv_pow, sec4ConstC_inv]
      have h1e : 0 ≤ 1 - Real.exp (-1) := by
        rw [← sec4ConstC_inv]; exact le_of_lt (inv_pos.mpr sec4ConstC_pos)
      exact pow_le_pow_left₀ h1e
        (one_sub_one_sub_pow_ge p.coe_nonneg (by exact_mod_cast hp) hα_pf) h
    have hpart2 : (2 * Real.exp (f : ℝ))⁻¹ ≤ (1 - (p : ℝ) ^ h) ^ L₀ := by
      rw [hph]
      have hL₀_ge1 : 1 ≤ L₀ := by nlinarith
      have hf_le_L₀ : (f : ℝ) ≤ (L₀ : ℝ) := by
        have : f ≤ L₀ := by nlinarith
        exact_mod_cast this
      have hmr := motwani_raghavan_lower hL₀_ge1 (Nat.cast_nonneg f) hf_le_L₀
      have hhalf : (1 / 2 : ℝ) ≤ 1 - (f : ℝ) ^ 2 / (L₀ : ℝ) := by
        have h2f2r : 2 * (f : ℝ) ^ 2 ≤ (L₀ : ℝ) := by exact_mod_cast h2f2
        have : (f : ℝ) ^ 2 / (L₀ : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hL₀_pos]; linarith
        linarith
      have hmul : (1 / 2 : ℝ) * Real.exp (-(f : ℝ)) ≤
          (1 - (f : ℝ) ^ 2 / (L₀ : ℝ)) * Real.exp (-(f : ℝ)) :=
        mul_le_mul_of_nonneg_right hhalf (le_of_lt (Real.exp_pos _))
      have heq : (2 * Real.exp (f : ℝ))⁻¹ = (1 / 2 : ℝ) * Real.exp (-(f : ℝ)) := by
        rw [mul_inv, Real.exp_neg]; ring
      rw [heq]; exact hmul.trans hmr
    have hCpos := sec4ConstC_pos
    calc (2 * Real.exp (f : ℝ) * sec4ConstC ^ h)⁻¹
        = (sec4ConstC ^ h)⁻¹ * (2 * Real.exp (f : ℝ))⁻¹ := by rw [mul_inv, mul_comm]
      _ ≤ (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ L₀ :=
          mul_le_mul hpart1 hpart2 (by positivity) (le_trans (by positivity) hpart1)
  have hq1 : q_single ≤ 1 := by
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.coe_nonneg
    have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
    have h1 : (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h ≤ 1 := by
      have ha0 : 0 ≤ 1 - (p : ℝ) ^ f := by linarith [pow_le_one₀ hp0 hp1 (n := f)]
      have ha1 : 1 - (p : ℝ) ^ f ≤ 1 := by linarith [pow_nonneg hp0 f]
      exact pow_le_one₀ (by linarith [pow_le_one₀ ha0 ha1 (n := α)])
        (by linarith [pow_nonneg ha0 α])
    have h20 : 0 ≤ (1 - (p : ℝ) ^ h) ^ L₀ :=
      pow_nonneg (by linarith [pow_le_one₀ hp0 hp1 (n := h)]) L₀
    have h2 : (1 - (p : ℝ) ^ h) ^ L₀ ≤ 1 :=
      pow_le_one₀ (by linarith [pow_le_one₀ hp0 hp1 (n := h)]) (by linarith [pow_nonneg hp0 h])
    calc (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * (1 - (p : ℝ) ^ h) ^ L₀
        ≤ 1 * 1 := mul_le_mul h1 h2 h20 (by norm_num)
      _ = 1 := one_mul 1
  -- Show `(1 - q_single)^K ≤ n^(-(3f + 2 + γ))`
  have hfail_pair : (1 - q_single) ^ K ≤ ((n : ℝ) ^ (3 * (f : ℝ) + 2 + γ))⁻¹ := by
    apply exp_neg_mul_le_inv_rpow hq1 (by positivity)
    rw [Real.log_rpow hn_pos]
    have hCpos := sec4ConstC_pos
    have hden_pos : 0 < 2 * Real.exp (f : ℝ) * sec4ConstC ^ h := by positivity
    have hK_ge : 2 * Real.exp (f : ℝ) * sec4ConstC ^ h *
        ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ)) ≤ (K : ℝ) := Nat.le_ceil _
    calc (3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ)
        = (2 * Real.exp (f : ℝ) * sec4ConstC ^ h *
            ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ))) *
          (2 * Real.exp (f : ℝ) * sec4ConstC ^ h)⁻¹ := by
            rw [mul_comm (2 * Real.exp (f : ℝ) * sec4ConstC ^ h),
              mul_inv_cancel_right₀ (ne_of_gt hden_pos)]
      _ ≤ (K : ℝ) * q_single :=
          mul_le_mul hK_ge hq_ge (by positivity) (Nat.cast_nonneg K)
  have hprod_le : (Cset.card : ℝ) * (1 - q_single) ^ K ≤ (n : ℝ) ^ (-γ) := by
    have h1 := mul_le_mul hCset_card hfail_pair (pow_nonneg (by linarith) K) (by positivity)
    refine h1.trans ?_
    rw [← Real.rpow_natCast (n : ℝ) (3 * f + 2), ← Real.rpow_neg (le_of_lt hn_pos),
      ← Real.rpow_add hn_pos]
    have hexp : ((3 * f + 2 : ℕ) : ℝ) + -(3 * (f : ℝ) + 2 + γ) = -γ := by push_cast; ring
    rw [hexp]
  -- Subset relation from `Cset` coverage to RPC coverage
  have hsub_rpc : {Ω : Fin K → (TreeCoinIdx α h (V × V) → Bool) |
        ∀ pf ∈ Cset, ∃ A ∈ DetSamplingTree.queryForest (toDetSamplingForest Ω) pf.2,
          Disjoint pf.1 A} ⊆
      {Ω | ∀ F : Finset (V × V), (∀ e ∈ F, W.graph.Adj e.1 e.2) → F.card ≤ f →
        ∀ s t : V, HasHopShortReplacementPath W L (F : Set (V × V)) s t →
          ∃ A ∈ DetSamplingTree.queryForest (toDetSamplingForest Ω) F,
            HasShortestReplacementPathIn W (DetSamplingTree.subgraphOfRemoved W A) L
              (F : Set (V × V)) s t} :=
    fun Ω hΩ ↦ hCset_covers (DetSamplingTree.queryForest (toDetSamplingForest Ω)) hΩ
  have hcov := prob_forest_uncapped_covers_all_ge (K := K) (α := α) (h := h) (f := f) (L := L₀)
    p hp Cset hCset_valid
  have hmono := PMF.toOuterMeasure_toReal_mono (samplingForestPMF K α h (V × V) p hp) hsub_rpc
  linarith

/-- **Lemma 14 (Early-stopping capped Algorithm 1, edge failures, unconditional on `f, L`)**:
Using `p = (f / (L₀ + f))^(1/h)`, `α = ⌈((L₀ + f) / f)^(f/h)⌉`,
`K = ⌈exp f * C^h * ((3 * f + 2 + γ) * log n + log 2)⌉`, and
`M = ⌈exp f * ((3 * f + 2 + γ) * log n + log 2)⌉`, early-stopping Algorithm 1
(`queryForestCapped M`) produces a valid `(L, f)`-RPC with probability at least `1 - n^(-γ)`,
with covering value `≤ K * α^h`, query steps `≤ f * α * h * K`, and deterministic subfamily size
`|𝒢_F| ≤ min M K` for every `F`. -/
theorem lemma_correctness_capped {V : Type} [Fintype V] [DecidableEq V]
    (W : WeightedDigraph V) {L f L₀ h : ℕ} {γ : ℝ}
    (hn : 2 ≤ Fintype.card V) (hf : 1 ≤ f) (hL₀ : 1 ≤ L₀)
    (hLmin : min L (Fintype.card V - 1) ≤ L₀) (hh : 1 ≤ h) :
    let n : ℕ := Fintype.card V
    let pReal : ℝ := ((f : ℝ) / ((L₀ : ℝ) + (f : ℝ))) ^ ((1 : ℝ) / (h : ℝ))
    let p : ℝ≥0 := ⟨pReal, Real.rpow_nonneg (by positivity) _⟩
    have hp : p ≤ 1 := by
      change ((f : ℝ) / ((L₀ : ℝ) + (f : ℝ))) ^ ((1 : ℝ) / (h : ℝ)) ≤ 1
      have hpos : (0 : ℝ) < (L₀ : ℝ) + (f : ℝ) := by positivity
      exact Real.rpow_le_one (by positivity)
        ((div_le_one hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) L₀])) (by positivity)
    let α : ℕ := Nat.ceil ((((L₀ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ)))
    let K : ℕ := Nat.ceil (Real.exp (f : ℝ) * sec4ConstC ^ h *
      ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2))
    let M : ℕ := Nat.ceil (Real.exp (f : ℝ) *
      ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2))
    1 - (n : ℝ) ^ (-γ) ≤
      ((samplingForestPMF K α h (V × V) p hp).toOuterMeasure
        {Ω | ∃ hcov,
          let C := DetSamplingTree.toReplacementPathCoveringCapped W (L := L) (f := f) M
            (toDetSamplingForest Ω) hcov
          C.coveringValue ≤ K * α ^ h ∧
          (∀ F : Finset (V × V), (C.query F).card ≤ min M K) ∧
          (∀ F : Finset (V × V), F.card ≤ f →
            DetSamplingTree.queryForestSteps (toDetSamplingForest Ω) F ≤
              f * α * h * K)}).toReal := by
  classical
  intro n pReal p hp α K M
  have hL₀_pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀
  have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨Cset, hCset_valid, hCset_card, hCset_covers⟩ :=
    edge_candidate_pairs_exists W (L := L) (f := f) (L₀ := L₀) hn hLmin
  have hph : (p : ℝ) ^ h = (f : ℝ) / ((L₀ : ℝ) + (f : ℝ)) := by
    change (((f : ℝ) / ((L₀ : ℝ) + (f : ℝ))) ^ ((1 : ℝ) / (h : ℝ))) ^ h = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hhne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (1 : ℝ) / (h : ℝ) * (h : ℝ) = 1 by field_simp, Real.rpow_one]
  have hα_pf : (1 : ℝ) ≤ (α : ℝ) * (p : ℝ) ^ f := by
    have hpf : (p : ℝ) ^ f = ((((L₀ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ)))⁻¹ := by
      change (((f : ℝ) / ((L₀ : ℝ) + (f : ℝ))) ^ ((1 : ℝ) / (h : ℝ))) ^ f = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 : ℝ) / (h : ℝ) * (f : ℝ) = (f : ℝ) / (h : ℝ) by ring,
        ← Real.inv_rpow (by positivity), inv_div]
    rw [hpf]
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact Nat.le_ceil _
  set q_leaf := (1 - (p : ℝ) ^ h) ^ L₀
  set q_single := (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * q_leaf
  have hql_ge : (Real.exp (f : ℝ))⁻¹ ≤ q_leaf := by
    dsimp only [q_leaf]
    rw [← Real.exp_neg, hph]
    exact one_sub_div_add_pow_ge_exp_neg hL₀ (Nat.cast_nonneg f)
  have hqs_ge : (Real.exp (f : ℝ) * sec4ConstC ^ h)⁻¹ ≤ q_single := by
    have hCpos := sec4ConstC_pos
    have hpart1 : (sec4ConstC ^ h)⁻¹ ≤ (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h := by
      rw [← inv_pow, sec4ConstC_inv]
      have h1e : 0 ≤ 1 - Real.exp (-1) := by
        rw [← sec4ConstC_inv]; exact le_of_lt (inv_pos.mpr hCpos)
      exact pow_le_pow_left₀ h1e
        (one_sub_one_sub_pow_ge p.coe_nonneg (by exact_mod_cast hp) hα_pf) h
    calc (Real.exp (f : ℝ) * sec4ConstC ^ h)⁻¹
        = (sec4ConstC ^ h)⁻¹ * (Real.exp (f : ℝ))⁻¹ := by rw [mul_inv, mul_comm]
      _ ≤ (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * q_leaf :=
          mul_le_mul hpart1 hql_ge (by positivity) (le_trans (by positivity) hpart1)
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.coe_nonneg
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  have hql0 : 0 ≤ q_leaf := pow_nonneg (by linarith [pow_le_one₀ hp0 hp1 (n := h)]) L₀
  have hql1 : q_leaf ≤ 1 :=
    pow_le_one₀ (by linarith [pow_le_one₀ hp0 hp1 (n := h)]) (by linarith [pow_nonneg hp0 h])
  have hqs1 : q_single ≤ 1 := by
    have ha0 : 0 ≤ 1 - (p : ℝ) ^ f := by linarith [pow_le_one₀ hp0 hp1 (n := f)]
    have ha1 : 1 - (p : ℝ) ^ f ≤ 1 := by linarith [pow_nonneg hp0 f]
    have h1 : (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h ≤ 1 :=
      pow_le_one₀ (by linarith [pow_le_one₀ ha0 ha1 (n := α)]) (by linarith [pow_nonneg ha0 α])
    calc (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * q_leaf
        ≤ 1 * 1 := mul_le_mul h1 hql1 hql0 (by norm_num)
      _ = 1 := one_mul 1
  set B : ℝ := 2 * (n : ℝ) ^ (3 * (f : ℝ) + 2 + γ)
  have hB_pos : 0 < B := by positivity
  have hlogB : Real.log B = (3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2 := by
    simp only [B]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos, add_comm]
  have hfail_K : (1 - q_single) ^ K ≤ B⁻¹ := by
    apply exp_neg_mul_le_inv_rpow hqs1 hB_pos
    rw [hlogB]
    have hCpos := sec4ConstC_pos
    have hden_pos : 0 < Real.exp (f : ℝ) * sec4ConstC ^ h := by positivity
    have hK_ge : Real.exp (f : ℝ) * sec4ConstC ^ h *
        ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2) ≤ (K : ℝ) := Nat.le_ceil _
    calc (3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2
        = (Real.exp (f : ℝ) * sec4ConstC ^ h *
            ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2)) *
          (Real.exp (f : ℝ) * sec4ConstC ^ h)⁻¹ := by
            rw [mul_comm (Real.exp (f : ℝ) * sec4ConstC ^ h),
              mul_inv_cancel_right₀ (ne_of_gt hden_pos)]
      _ ≤ (K : ℝ) * q_single := mul_le_mul hK_ge hqs_ge (by positivity) (Nat.cast_nonneg K)
  have hfail_M : (1 - q_leaf) ^ M ≤ B⁻¹ := by
    apply exp_neg_mul_le_inv_rpow hql1 hB_pos
    rw [hlogB]
    have hM_ge : Real.exp (f : ℝ) *
        ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2) ≤ (M : ℝ) := Nat.le_ceil _
    calc (3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2
        = (Real.exp (f : ℝ) *
            ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2)) *
          (Real.exp (f : ℝ))⁻¹ := by
            rw [mul_comm (Real.exp (f : ℝ)), mul_inv_cancel_right₀ (ne_of_gt (Real.exp_pos _))]
      _ ≤ (M : ℝ) * q_leaf := mul_le_mul hM_ge hql_ge (by positivity) (Nat.cast_nonneg M)
  have hprod_le : (Cset.card : ℝ) * ((1 - q_single) ^ K + (1 - q_leaf) ^ M) ≤ (n : ℝ) ^ (-γ) := by
    have hsum : (1 - q_single) ^ K + (1 - q_leaf) ^ M ≤ ((n : ℝ) ^ (3 * (f : ℝ) + 2 + γ))⁻¹ := by
      have h2B : B⁻¹ + B⁻¹ = ((n : ℝ) ^ (3 * (f : ℝ) + 2 + γ))⁻¹ := by
        simp only [B, mul_inv]; ring
      linarith
    have h1 := mul_le_mul hCset_card hsum
      (add_nonneg (pow_nonneg (by linarith) K) (pow_nonneg (by linarith) M)) (by positivity)
    refine h1.trans ?_
    rw [← Real.rpow_natCast (n : ℝ) (3 * f + 2), ← Real.rpow_neg (le_of_lt hn_pos),
      ← Real.rpow_add hn_pos]
    have hexp : ((3 * f + 2 : ℕ) : ℝ) + -(3 * (f : ℝ) + 2 + γ) = -γ := by push_cast; ring
    rw [hexp]
  have hsub_rpc : {Ω : Fin K → (TreeCoinIdx α h (V × V) → Bool) |
        ∀ pf ∈ Cset, ∃ A ∈ DetSamplingTree.queryForestCapped M (toDetSamplingForest Ω) pf.2,
          Disjoint pf.1 A} ⊆
      {Ω | ∃ hcov,
        let C := DetSamplingTree.toReplacementPathCoveringCapped W (L := L) (f := f) M
          (toDetSamplingForest Ω) hcov
        C.coveringValue ≤ K * α ^ h ∧
        (∀ F : Finset (V × V), (C.query F).card ≤ min M K) ∧
        (∀ F : Finset (V × V), F.card ≤ f →
          DetSamplingTree.queryForestSteps (toDetSamplingForest Ω) F ≤ f * α * h * K)} := by
    intro Ω hΩ
    have hcov_rpc := hCset_covers (DetSamplingTree.queryForestCapped M (toDetSamplingForest Ω)) hΩ
    refine ⟨hcov_rpc,
      DetSamplingTree.toReplacementPathCoveringCapped_coveringValue_le W M _ hcov_rpc,
      DetSamplingTree.toReplacementPathCoveringCapped_query_card_le W M _ hcov_rpc,
      fun F hF ↦ (DetSamplingTree.queryForestSteps_le _ F).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hF)))⟩
  have hcov := prob_forest_capped_covers_all_ge (K := K) (α := α) (h := h) (f := f) (L := L₀)
    p hp M Cset hCset_valid
  have hmono := PMF.toOuterMeasure_toReal_mono (samplingForestPMF K α h (V × V) p hp) hsub_rpc
  linarith

/-- **Lemma 14 (Early-stopping capped Algorithm 1, vertex failures)** (`main.tex:382`):
Sampling vertex subsets `A_x ⊆ V` with `L₁ ≥ min L (n - 1) + 1` (since a path of `≤ L'` edges has
`≤ L' + 1` vertices) produces a valid `VertexReplacementPathCovering W L f` with probability at
least `1 - n^(-γ)`, covering value `≤ K * α^h`, query steps `≤ f * α * h * K`, and
deterministic subfamily size `|𝒢_F| ≤ min M K`. -/
theorem lemma_correctness_vertex_capped {V : Type} [Fintype V] [DecidableEq V]
    (W : WeightedDigraph V) {L f L₁ h : ℕ} {γ : ℝ}
    (hn : 2 ≤ Fintype.card V) (hf : 1 ≤ f) (hL₁ : 1 ≤ L₁)
    (hLmin : min L (Fintype.card V - 1) + 1 ≤ L₁) (hh : 1 ≤ h) :
    let n : ℕ := Fintype.card V
    let pReal : ℝ := ((f : ℝ) / ((L₁ : ℝ) + (f : ℝ))) ^ ((1 : ℝ) / (h : ℝ))
    let p : ℝ≥0 := ⟨pReal, Real.rpow_nonneg (by positivity) _⟩
    have hp : p ≤ 1 := by
      change ((f : ℝ) / ((L₁ : ℝ) + (f : ℝ))) ^ ((1 : ℝ) / (h : ℝ)) ≤ 1
      have hpos : (0 : ℝ) < (L₁ : ℝ) + (f : ℝ) := by positivity
      exact Real.rpow_le_one (by positivity)
        ((div_le_one hpos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) L₁])) (by positivity)
    let α : ℕ := Nat.ceil ((((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ)))
    let K : ℕ := Nat.ceil (Real.exp (f : ℝ) * sec4ConstC ^ h *
      ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2))
    let M : ℕ := Nat.ceil (Real.exp (f : ℝ) *
      ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2))
    1 - (n : ℝ) ^ (-γ) ≤
      ((samplingForestPMF K α h V p hp).toOuterMeasure
        {Ω | ∃ hcov,
          let C := DetSamplingTree.toVertexReplacementPathCoveringCapped W (L := L) (f := f) M
            (toDetSamplingForest Ω) hcov
          C.coveringValue ≤ K * α ^ h ∧
          (∀ F : Finset V, (C.query F).card ≤ min M K) ∧
          (∀ F : Finset V, F.card ≤ f →
            DetSamplingTree.queryForestSteps (toDetSamplingForest Ω) F ≤
              f * α * h * K)}).toReal := by
  classical
  intro n pReal p hp α K M
  have hL₁_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast hL₁
  have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨Cset, hCset_valid, hCset_card, hCset_covers⟩ :=
    vertex_candidate_pairs_exists W (L := L) (f := f) (L₁ := L₁) hn hLmin
  have hph : (p : ℝ) ^ h = (f : ℝ) / ((L₁ : ℝ) + (f : ℝ)) := by
    change (((f : ℝ) / ((L₁ : ℝ) + (f : ℝ))) ^ ((1 : ℝ) / (h : ℝ))) ^ h = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hhne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (1 : ℝ) / (h : ℝ) * (h : ℝ) = 1 by field_simp, Real.rpow_one]
  have hα_pf : (1 : ℝ) ≤ (α : ℝ) * (p : ℝ) ^ f := by
    have hpf : (p : ℝ) ^ f = ((((L₁ : ℝ) + (f : ℝ)) / (f : ℝ)) ^ ((f : ℝ) / (h : ℝ)))⁻¹ := by
      change (((f : ℝ) / ((L₁ : ℝ) + (f : ℝ))) ^ ((1 : ℝ) / (h : ℝ))) ^ f = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 : ℝ) / (h : ℝ) * (f : ℝ) = (f : ℝ) / (h : ℝ) by ring,
        ← Real.inv_rpow (by positivity), inv_div]
    rw [hpf]
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact Nat.le_ceil _
  set q_leaf := (1 - (p : ℝ) ^ h) ^ L₁
  set q_single := (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * q_leaf
  have hql_ge : (Real.exp (f : ℝ))⁻¹ ≤ q_leaf := by
    dsimp only [q_leaf]
    rw [← Real.exp_neg, hph]
    exact one_sub_div_add_pow_ge_exp_neg hL₁ (Nat.cast_nonneg f)
  have hqs_ge : (Real.exp (f : ℝ) * sec4ConstC ^ h)⁻¹ ≤ q_single := by
    have hCpos := sec4ConstC_pos
    have hpart1 : (sec4ConstC ^ h)⁻¹ ≤ (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h := by
      rw [← inv_pow, sec4ConstC_inv]
      have h1e : 0 ≤ 1 - Real.exp (-1) := by
        rw [← sec4ConstC_inv]; exact le_of_lt (inv_pos.mpr hCpos)
      exact pow_le_pow_left₀ h1e
        (one_sub_one_sub_pow_ge p.coe_nonneg (by exact_mod_cast hp) hα_pf) h
    calc (Real.exp (f : ℝ) * sec4ConstC ^ h)⁻¹
        = (sec4ConstC ^ h)⁻¹ * (Real.exp (f : ℝ))⁻¹ := by rw [mul_inv, mul_comm]
      _ ≤ (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * q_leaf :=
          mul_le_mul hpart1 hql_ge (by positivity) (le_trans (by positivity) hpart1)
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.coe_nonneg
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  have hql0 : 0 ≤ q_leaf := pow_nonneg (by linarith [pow_le_one₀ hp0 hp1 (n := h)]) L₁
  have hql1 : q_leaf ≤ 1 :=
    pow_le_one₀ (by linarith [pow_le_one₀ hp0 hp1 (n := h)]) (by linarith [pow_nonneg hp0 h])
  have hqs1 : q_single ≤ 1 := by
    have ha0 : 0 ≤ 1 - (p : ℝ) ^ f := by linarith [pow_le_one₀ hp0 hp1 (n := f)]
    have ha1 : 1 - (p : ℝ) ^ f ≤ 1 := by linarith [pow_nonneg hp0 f]
    have h1 : (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h ≤ 1 :=
      pow_le_one₀ (by linarith [pow_le_one₀ ha0 ha1 (n := α)]) (by linarith [pow_nonneg ha0 α])
    calc (1 - (1 - (p : ℝ) ^ f) ^ α) ^ h * q_leaf
        ≤ 1 * 1 := mul_le_mul h1 hql1 hql0 (by norm_num)
      _ = 1 := one_mul 1
  set B : ℝ := 2 * (n : ℝ) ^ (3 * (f : ℝ) + 2 + γ)
  have hB_pos : 0 < B := by positivity
  have hlogB : Real.log B = (3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2 := by
    simp only [B]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hn_pos, add_comm]
  have hfail_K : (1 - q_single) ^ K ≤ B⁻¹ := by
    apply exp_neg_mul_le_inv_rpow hqs1 hB_pos
    rw [hlogB]
    have hCpos := sec4ConstC_pos
    have hden_pos : 0 < Real.exp (f : ℝ) * sec4ConstC ^ h := by positivity
    have hK_ge : Real.exp (f : ℝ) * sec4ConstC ^ h *
        ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2) ≤ (K : ℝ) := Nat.le_ceil _
    calc (3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2
        = (Real.exp (f : ℝ) * sec4ConstC ^ h *
            ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2)) *
          (Real.exp (f : ℝ) * sec4ConstC ^ h)⁻¹ := by
            rw [mul_comm (Real.exp (f : ℝ) * sec4ConstC ^ h),
              mul_inv_cancel_right₀ (ne_of_gt hden_pos)]
      _ ≤ (K : ℝ) * q_single := mul_le_mul hK_ge hqs_ge (by positivity) (Nat.cast_nonneg K)
  have hfail_M : (1 - q_leaf) ^ M ≤ B⁻¹ := by
    apply exp_neg_mul_le_inv_rpow hql1 hB_pos
    rw [hlogB]
    have hM_ge : Real.exp (f : ℝ) *
        ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2) ≤ (M : ℝ) := Nat.le_ceil _
    calc (3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2
        = (Real.exp (f : ℝ) *
            ((3 * (f : ℝ) + 2 + γ) * Real.log (n : ℝ) + Real.log 2)) *
          (Real.exp (f : ℝ))⁻¹ := by
            rw [mul_comm (Real.exp (f : ℝ)), mul_inv_cancel_right₀ (ne_of_gt (Real.exp_pos _))]
      _ ≤ (M : ℝ) * q_leaf := mul_le_mul hM_ge hql_ge (by positivity) (Nat.cast_nonneg M)
  have hprod_le : (Cset.card : ℝ) * ((1 - q_single) ^ K + (1 - q_leaf) ^ M) ≤ (n : ℝ) ^ (-γ) := by
    have hsum : (1 - q_single) ^ K + (1 - q_leaf) ^ M ≤ ((n : ℝ) ^ (3 * (f : ℝ) + 2 + γ))⁻¹ := by
      have h2B : B⁻¹ + B⁻¹ = ((n : ℝ) ^ (3 * (f : ℝ) + 2 + γ))⁻¹ := by
        simp only [B, mul_inv]; ring
      linarith
    have h1 := mul_le_mul hCset_card hsum
      (add_nonneg (pow_nonneg (by linarith) K) (pow_nonneg (by linarith) M)) (by positivity)
    refine h1.trans ?_
    rw [← Real.rpow_natCast (n : ℝ) (3 * f + 2), ← Real.rpow_neg (le_of_lt hn_pos),
      ← Real.rpow_add hn_pos]
    have hexp : ((3 * f + 2 : ℕ) : ℝ) + -(3 * (f : ℝ) + 2 + γ) = -γ := by push_cast; ring
    rw [hexp]
  have hsub_rpc : {Ω : Fin K → (TreeCoinIdx α h V → Bool) |
        ∀ pf ∈ Cset, ∃ A ∈ DetSamplingTree.queryForestCapped M (toDetSamplingForest Ω) pf.2,
          Disjoint pf.1 A} ⊆
      {Ω | ∃ hcov,
        let C := DetSamplingTree.toVertexReplacementPathCoveringCapped W (L := L) (f := f) M
          (toDetSamplingForest Ω) hcov
        C.coveringValue ≤ K * α ^ h ∧
        (∀ F : Finset V, (C.query F).card ≤ min M K) ∧
        (∀ F : Finset V, F.card ≤ f →
          DetSamplingTree.queryForestSteps (toDetSamplingForest Ω) F ≤ f * α * h * K)} := by
    intro Ω hΩ
    have hcov_rpc := hCset_covers (DetSamplingTree.queryForestCapped M (toDetSamplingForest Ω)) hΩ
    refine ⟨hcov_rpc,
      DetSamplingTree.toVertexReplacementPathCoveringCapped_coveringValue_le W M _ hcov_rpc,
      DetSamplingTree.toVertexReplacementPathCoveringCapped_query_card_le W M _ hcov_rpc,
      fun F hF ↦ (DetSamplingTree.queryForestSteps_le _ F).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hF)))⟩
  have hcov := prob_forest_capped_covers_all_ge (K := K) (α := α) (h := h) (f := f) (L := L₁)
    p hp M Cset hCset_valid
  have hmono := PMF.toOuterMeasure_toReal_mono (samplingForestPMF K α h V p hp) hsub_rpc
  linarith

/-! ### Section 4 / Theorem 5 Counterexamples (`main.tex:386, 1220-1225`) -/

private theorem queryTree_empty_isSome {U : Type*} [DecidableEq U] {α : ℕ} (hα : 1 ≤ α) :
    ∀ {h : ℕ} (T : DetSamplingTree U α h), (T.queryTree ∅).isSome = true
  | 0, .leaf A => by
    simp [DetSamplingTree.queryTree_leaf]
  | h + 1, .node A c => by
    simp only [DetSamplingTree.queryTree_node, Finset.empty_subset, ↓reduceIte]
    have hne : List.finRange α ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_finRange, List.length_nil] at this
      omega
    cases hfr : List.finRange α with
    | nil => exact absurd hfr hne
    | cons j _ =>
      simp only [List.find?_cons, decide_true]
      exact queryTree_empty_isSome hα (c j)

/-- **Counterexample to the unmodified Algorithm 1 query-size claim (`main.tex:1220-1225`)**:
On the valid fault set `F = ∅` (which has `|F| = 0 ≤ f`), every height-`h` sampling tree with
branching factor `α ≥ 1` reaches a leaf deterministically (since `∅ ⊆ A_x` at every node).
Consequently, unmodified Algorithm 1 returns all `K` leaves with probability `1` — refuting the
claim at `main.tex:1222-1225` that every query `F` reaches a leaf with probability `1 / C^h` and
thus yields `|𝒢_F| = O(f e^f log n)` w.h.p. without early stopping. -/
theorem counterexample_unmodified_alg1_empty_fault {K α h : ℕ} {U : Type*}
    [Fintype U] [DecidableEq U] (hα : 1 ≤ α) (p : ℝ≥0) (hp : p ≤ 1) :
    ((samplingForestPMF K α h U p hp).toOuterMeasure
      {Ω | (DetSamplingTree.queryForest (toDetSamplingForest Ω) ∅).length = K}).toReal = 1 := by
  have huniv : {Ω : Fin K → (TreeCoinIdx α h U → Bool) |
      (DetSamplingTree.queryForest (toDetSamplingForest Ω) ∅).length = K} = Set.univ := by
    ext Ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact DetSamplingTree.length_queryForest_eq_of_all_some (toDetSamplingForest Ω) ∅
      (fun i ↦ queryTree_empty_isSome hα (toDetSamplingForest Ω i))
  rw [huniv]
  exact pmf_univ_toReal _

private theorem tendsto_log_mul_div_self_sec4 {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.log (c * x) / x) atTop (𝓝 0) := by
  have hsub := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hcomp : Tendsto (fun x : ℝ ↦ c * (Real.log (c * x) ^ 1 / (1 * (c * x) + 0)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (hsub.comp (tendsto_id.const_mul_atTop hc)).const_mul c
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [pow_one, one_mul, add_zero]
  field_simp

/-- **Counterexample to the literal second clause of Theorem 5 (`main.tex:386`) when `L < f`**:
Taking `n k = k + 16`, `L k = 2`, and `f k = max 1 ⌊log (n k) / log (log (n k))⌋` satisfies
`f k ≥ 1`, `L k ≥ 1`, `n k → ∞`, and `f k = o(log (n k))`. Yet for every `ε : ℕ → ℝ` with
`ε k → 0`, the literal claimed covering-value bound `(L k / f k)^(f k) * (n k)^(ε k)` is
eventually strictly less than `1`, contradicting `1 ≤ C.coveringValue` on every nonempty graph.
Thus the second clause of Theorem 5 requires `f ≤ L` (or `max ((L / f)^f) 1 * n^{o(1)}`). -/
theorem counterexample_theorem3_second_clause_small_L :
    ∃ (n f L : ℕ → ℕ),
      (∀ k, 2 ≤ n k) ∧ (∀ k, 1 ≤ f k) ∧ (∀ k, 1 ≤ L k) ∧
      Tendsto (fun k ↦ (n k : ℝ)) atTop atTop ∧
      Tendsto (fun k ↦ (f k : ℝ) / Real.log (n k)) atTop (𝓝 0) ∧
      ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) →
        ∀ᶠ k in atTop, ∀ (V : Type) [Fintype V], Fintype.card V = n k →
          ∀ (W : WeightedDigraph V) (C : ReplacementPathCovering W (L k) (f k)),
            ((L k : ℝ) / (f k : ℝ)) ^ (f k) * (n k : ℝ) ^ (ε k) < (C.coveringValue : ℝ) := by
  let n : ℕ → ℕ := fun k ↦ k + 16
  let L : ℕ → ℕ := fun _ ↦ 2
  let f : ℕ → ℕ := fun k ↦ max 1 (Nat.floor (Real.log (n k) / Real.log (Real.log (n k))))
  have hn_top : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 16) atTop atTop :=
      h1.atTop_add tendsto_const_nhds
    simpa [n] using h2
  have hx_top : Tendsto (fun k ↦ Real.log (n k)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn_top
  have hy_top : Tendsto (fun k ↦ Real.log (Real.log (n k))) atTop atTop :=
    Real.tendsto_log_atTop.comp hx_top
  have hfo : Tendsto (fun k ↦ (f k : ℝ) / Real.log (n k)) atTop (𝓝 0) := by
    have hup : Tendsto (fun k ↦ 1 / Real.log (n k) + 1 / Real.log (Real.log (n k)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ (1 : ℝ) / Real.log (n k)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hx_top
      have h2 : Tendsto (fun k ↦ (1 : ℝ) / Real.log (Real.log (n k))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hy_top
      simpa only [add_zero] using h1.add h2
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [hx_top.eventually (eventually_gt_atTop (0 : ℝ))] with k hxk
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hxk)
    · filter_upwards [hx_top.eventually (eventually_ge_atTop (1 : ℝ)),
        hy_top.eventually (eventually_ge_atTop (1 : ℝ))] with k hxk hyk
      have hfk_le : (f k : ℝ) ≤ 1 + Real.log (n k) / Real.log (Real.log (n k)) := by
        simp only [f]
        have hfl : (Nat.floor (Real.log (n k) / Real.log (Real.log (n k))) : ℝ) ≤
            Real.log (n k) / Real.log (Real.log (n k)) := Nat.floor_le (by positivity)
        have : ((max 1 (Nat.floor (Real.log (n k) / Real.log (Real.log (n k)))) : ℕ) : ℝ) =
            max (1 : ℝ) (Nat.floor (Real.log (n k) / Real.log (Real.log (n k))) : ℝ) := by
          push_cast; rfl
        rw [this]
        have hdiv_nn : 0 ≤ Real.log (n k) / Real.log (Real.log (n k)) := by positivity
        exact max_le (by linarith) (by linarith)
      have hdiv := div_le_div_of_nonneg_right hfk_le (le_of_lt (by linarith : 0 < Real.log (n k)))
      refine hdiv.trans_eq ?_
      field_simp [ne_of_gt (by linarith : 0 < Real.log (n k)),
        ne_of_gt (by linarith : 0 < Real.log (Real.log (n k)))]
  refine ⟨n, f, L, fun k ↦ by dsimp only [n]; omega, fun k ↦ le_max_left _ _, fun _ ↦ by norm_num,
    hn_top, hfo, ?_⟩
  intro ε hε0
  have hxy_top : Tendsto (fun k ↦ Real.log (n k) / Real.log (Real.log (n k))) atTop atTop := by
    have hlogx_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [one_mul] using tendsto_log_mul_div_self_sec4 (by norm_num : (0 : ℝ) < 1)
    have hinv : Tendsto (fun k ↦ Real.log (Real.log (n k)) / Real.log (n k)) atTop (𝓝 0) :=
      hlogx_div.comp hx_top
    have hinv_pos : ∀ᶠ k in atTop, 0 < Real.log (Real.log (n k)) / Real.log (n k) := by
      filter_upwards [hx_top.eventually (eventually_gt_atTop (0 : ℝ)),
        hy_top.eventually (eventually_gt_atTop (0 : ℝ))] with k hxk hyk
      exact div_pos hyk hxk
    have htop := Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv hinv_pos)
    exact htop.congr fun k ↦ by simp [inv_div]
  have hlog4y_div : Tendsto (fun k ↦ Real.log (4 * Real.log (Real.log (n k))) /
      Real.log (Real.log (n k))) atTop (𝓝 0) :=
    (tendsto_log_mul_div_self_sec4 (by norm_num : (0 : ℝ) < 4)).comp hy_top
  filter_upwards [hx_top.eventually (eventually_ge_atTop (4 : ℝ)),
    hy_top.eventually (eventually_ge_atTop (2 : ℝ)),
    hxy_top.eventually (eventually_ge_atTop (8 : ℝ)),
    hlog4y_div.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hε0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 8))]
    with k hxk hyk hxyk hlog4y hεk
  intro V _ hcardV W C
  set x : ℝ := Real.log (n k)
  set y : ℝ := Real.log x
  have hnk_pos : (0 : ℝ) < (n k : ℝ) := by positivity
  have hfk_ge : x / (2 * y) ≤ (f k : ℝ) := by
    have hfl : x / y - 1 < (Nat.floor (x / y) : ℝ) := by
      linarith [Nat.lt_floor_add_one (x / y)]
    have hle_max : (Nat.floor (x / y) : ℝ) ≤ (f k : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.floor (x / y))
    have h1 : x / (2 * y) ≤ x / y - 1 := by
      have : x / (2 * y) = (1 / 2 : ℝ) * (x / y) := by ring
      linarith
    linarith
  have hfk_ge4 : (4 : ℝ) ≤ (f k : ℝ) := by
    have : (4 : ℝ) ≤ x / (2 * y) := by
      have : x / (2 * y) = (1 / 2 : ℝ) * (x / y) := by ring
      linarith
    linarith
  have hlog_fk2 : (1 / 2 : ℝ) * y ≤ Real.log ((f k : ℝ) / 2) := by
    have hle : x / (4 * y) ≤ (f k : ℝ) / 2 := by
      have : x / (4 * y) = (x / (2 * y)) / 2 := by ring
      linarith
    have hlog_le : Real.log (x / (4 * y)) ≤ Real.log ((f k : ℝ) / 2) :=
      Real.log_le_log (by positivity) hle
    have hlog_div : Real.log (x / (4 * y)) = y - Real.log (4 * y) := by
      rw [Real.log_div (by positivity) (by positivity)]
    have h4y_le : Real.log (4 * y) ≤ (1 / 2 : ℝ) * y := by
      have := (div_le_iff₀ (show 0 < y by linarith)).mp hlog4y
      linarith
    linarith
  have hlog_neg : (f k : ℝ) * Real.log (2 / (f k : ℝ)) + ε k * x < 0 := by
    have hlog_inv : Real.log (2 / (f k : ℝ)) = - Real.log ((f k : ℝ) / 2) := by
      rw [← Real.log_inv, inv_div]
    have hprod : (1 / 4 : ℝ) * x ≤ (f k : ℝ) * Real.log ((f k : ℝ) / 2) := by
      calc (1 / 4 : ℝ) * x = (x / (2 * y)) * ((1 / 2 : ℝ) * y) := by
            field_simp [ne_of_gt (show 0 < y by linarith)]; ring
        _ ≤ (f k : ℝ) * Real.log ((f k : ℝ) / 2) :=
            mul_le_mul hfk_ge hlog_fk2 (by positivity) (by positivity)
    rw [hlog_inv]
    nlinarith
  have hlt1 : ((L k : ℝ) / (f k : ℝ)) ^ (f k) * (n k : ℝ) ^ (ε k) < 1 := by
    have hpos : 0 < ((L k : ℝ) / (f k : ℝ)) ^ (f k) * (n k : ℝ) ^ (ε k) := by
      simp only [L]; positivity
    have hlog_eq : Real.log (((L k : ℝ) / (f k : ℝ)) ^ (f k) * (n k : ℝ) ^ (ε k)) =
        (f k : ℝ) * Real.log (2 / (f k : ℝ)) + ε k * x := by
      simp only [L, Nat.cast_ofNat]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hnk_pos]
    calc ((L k : ℝ) / (f k : ℝ)) ^ (f k) * (n k : ℝ) ^ (ε k)
        = Real.exp (Real.log (((L k : ℝ) / (f k : ℝ)) ^ (f k) * (n k : ℝ) ^ (ε k))) :=
          (Real.exp_log hpos).symm
      _ = Real.exp ((f k : ℝ) * Real.log (2 / (f k : ℝ)) + ε k * x) := by rw [hlog_eq]
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hlog_neg
      _ = 1 := Real.exp_zero
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [hcardV]; dsimp only [n]; omega)
  have hone : (1 : ℝ) ≤ (C.coveringValue : ℝ) := by
    exact_mod_cast C.one_le_coveringValue
  linarith

attribute [nolint defsWithUnderscore]
  sec4ConstC samplingForestPMF toDetSamplingForest

end Papers.arxiv_2604_27966
