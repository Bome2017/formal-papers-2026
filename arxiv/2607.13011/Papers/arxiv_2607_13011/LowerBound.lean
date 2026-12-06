module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Shreya Nasa, Cameron
   Seth, "Testing the Independent Set Property in Hypergraphs", arXiv:2607.13011,
   https://arxiv.org/abs/2607.13011. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13011.Defs
public import Papers.arxiv_2607_13011.ContainerAlgorithm
public import Papers.arxiv_2607_13011.UpperBound
import Papers.arxiv_2607_13011.HypergeometricBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Hypergeometric.Moments

/-!
# Lower Bound, Tightness Remark, and Non-Vacuity Witnesses

This module formalizes:
1. **Langberg's planted-independent-set hypergraph** (`main.tex:574-600`) and the proof that it
   is `ε`-far from having a `ρ n`-independent set (`plantedIndepHypergraph_isFarFromRhoIndep`).
2. **Remark 1 (`remark:containerLemmaTightness`, `main.tex:466-473`)**: near-tightness of the
   `ρ`-dependence in Lemma 1 on the planted-independent-set hypergraph
   (`containerLemma_tightness_example`).
3. **Sharp repaired Appendix A lower bounds** (`main.tex:560-615`):
   - `appendix_lowerBound_repaired`: exact paper sample size `s = ⌊ρ^(2q-1) / (8 (q-1)!^2 ε^2)⌋₊`
     under explicit non-asymptotic bounds and `ρ ≤ 1 / 2`.
   - `appendix_lowerBound_repaired_general`: general `ρ ∈ (0, 1)` bound at sample size
     `s = ⌊ρ^(2q-1) (1 - ρ) / (8 (q-1)!^2 ε^2)⌋₊`.
   (The companion module `Papers.arxiv_2607_13011.AppendixCounterexamples` proves two
   unconditional counterexamples showing why both repairs are necessary.)
4. **Non-degenerate joint non-vacuity witnesses** for the core definitions and Theorem 1.

## Main definitions

- `Papers.arxiv_2607_13011.plantedIndepHypergraph`: complete `q`-uniform hypergraph minus all
  edges contained in a planted independent set `A`.

## Main results

- `Papers.arxiv_2607_13011.plantedIndepHypergraph_isFarFromRhoIndep`: Appendix A Part 1.
- `Papers.arxiv_2607_13011.containerLemma_tightness_example`: Remark 1 tightness proof.
- `Papers.arxiv_2607_13011.appendix_lowerBound_repaired`: sharp repaired Appendix A lower bound
  for `ρ ≤ 1 / 2` at the exact paper sample size.
- `Papers.arxiv_2607_13011.appendix_lowerBound_repaired_general`: sharp repaired Appendix A
  lower bound for all `ρ ∈ (0, 1)`.
- `Papers.arxiv_2607_13011.nonvacuity_witness_graph_fin6` and
  `Papers.arxiv_2607_13011.nonvacuity_witness_hypergraph3_fin6`: concrete witnesses.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

namespace Papers.arxiv_2607_13011

/-! ### Part 1: Langberg's Planted-IS Hypergraph and `ε`-Farness (`main.tex:574-600`) -/

/-- The `q`-uniform hypergraph on `V` obtained by planting an independent set `A` in the complete
`q`-uniform hypergraph: its edges are all `q`-subsets of `V` not contained in `A`
(`main.tex:468, 574-580`). -/
def plantedIndepHypergraph (q : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (A : Finset V) :
    UniformHypergraph q V where
  edges := (Finset.univ.powersetCard q).filter fun e ↦ ¬ (e ⊆ A)
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Membership characterization for edges of `plantedIndepHypergraph`. -/
theorem mem_edges_plantedIndepHypergraph {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {A e : Finset V} :
    e ∈ (plantedIndepHypergraph q A).edges ↔ e.card = q ∧ ¬ e ⊆ A := by
  simp [plantedIndepHypergraph, mem_filter, mem_powersetCard]

/-- The planted set `A` is always a strong independent set of `plantedIndepHypergraph q A`. -/
theorem isStrongIndep_plantedIndepHypergraph_self {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (A : Finset V) : (plantedIndepHypergraph q A).IsStrongIndep A := by
  rw [UniformHypergraph.isStrongIndep_iff]
  intro e he heA
  exact (mem_edges_plantedIndepHypergraph.mp he).2 heA

/-- For `q ≥ 1`, a subset `I` is an independent set of `plantedIndepHypergraph q A` if and only
if either `I.card < q` or `I ⊆ A`. -/
theorem isStrongIndep_plantedIndepHypergraph_iff {q : ℕ} (hq : 1 ≤ q) {V : Type*} [Fintype V]
    [DecidableEq V] {A I : Finset V} :
    (plantedIndepHypergraph q A).IsStrongIndep I ↔ I.card < q ∨ I ⊆ A := by
  constructor
  · intro hI
    by_contra h
    push Not at h
    obtain ⟨hqI, hnotA⟩ := h
    obtain ⟨v, hvI, hvA⟩ := Finset.not_subset.mp hnotA
    have hcard_er : q - 1 ≤ (I.erase v).card := by
      rw [card_erase_of_mem hvI]; omega
    obtain ⟨f, hfsub, hfcard⟩ := Finset.exists_subset_card_eq hcard_er
    have hvf : v ∉ f := fun hmem ↦ (mem_erase.mp (hfsub hmem)).1 rfl
    have he_card : (insert v f).card = q := by
      rw [card_insert_of_notMem hvf, hfcard]; omega
    have he_notA : ¬ insert v f ⊆ A := fun hsub ↦ hvA (hsub (mem_insert_self v f))
    have he_edge : insert v f ∈ (plantedIndepHypergraph q A).edges :=
      mem_edges_plantedIndepHypergraph.mpr ⟨he_card, he_notA⟩
    have he_subI : insert v f ⊆ I := insert_subset hvI (hfsub.trans (erase_subset v I))
    exact (UniformHypergraph.isStrongIndep_iff.mp hI) (insert v f) he_edge he_subI
  · rintro (hlt | hIA)
    · rw [UniformHypergraph.isStrongIndep_iff]
      intro e he heI
      have h1 : e.card = q := (mem_edges_plantedIndepHypergraph.mp he).1
      have h2 : e.card ≤ I.card := card_le_card heI
      omega
    · exact (isStrongIndep_plantedIndepHypergraph_self A).subset hIA

/-- Exact edge count of an induced subhypergraph of `plantedIndepHypergraph q A`:
`#(H[S].edges) = choose |S| q - choose |S ∩ A| q`. -/
theorem card_edges_induce_plantedIndepHypergraph {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (A S : Finset V) :
    ((plantedIndepHypergraph q A).induce S).edges.card =
      S.card.choose q - (S ∩ A).card.choose q := by
  have heq : ((plantedIndepHypergraph q A).induce S).edges =
      S.powersetCard q \ (S ∩ A).powersetCard q := by
    ext e
    simp only [UniformHypergraph.mem_induce_edges_iff, mem_edges_plantedIndepHypergraph,
      mem_sdiff, mem_powersetCard]
    constructor
    · rintro ⟨⟨hcard, hnotA⟩, heS⟩
      refine ⟨⟨heS, hcard⟩, fun ⟨heSA, _⟩ ↦ hnotA (heSA.trans inter_subset_right)⟩
    · rintro ⟨⟨heS, hcard⟩, hnotSA⟩
      exact ⟨⟨hcard, fun heA ↦ hnotSA ⟨subset_inter heS heA, hcard⟩⟩, heS⟩
  have hsub : (S ∩ A).powersetCard q ⊆ S.powersetCard q :=
    powersetCard_mono inter_subset_left
  rw [heq, card_sdiff_of_subset hsub, card_powersetCard, card_powersetCard]

private theorem pow_sub_div_factorial_le_choose (m q : ℕ) (hqm : q ≤ m) :
    (((m : ℝ) - (q : ℝ)) ^ q) / (q.factorial : ℝ) ≤ (m.choose q : ℝ) := by
  have hfac_pos : (0 : ℝ) < (q.factorial : ℝ) := by positivity
  rw [div_le_iff₀ hfac_pos]
  have hnat : (m - q) ^ q ≤ m.choose q * q.factorial := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    rw [Nat.descFactorial_eq_prod_range]
    calc
      (m - q) ^ q = ∏ _i ∈ Finset.range q, (m - q) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range q, (m - i) := by
        refine Finset.prod_le_prod fun i hi ↦ ?_
        have hiq : i < q := Finset.mem_range.mp hi
        omega
  have hr : (((m - q : ℕ) : ℝ) ^ q) ≤ (m.choose q : ℝ) * (q.factorial : ℝ) := by
    exact_mod_cast hnat
  rwa [Nat.cast_sub hqm] at hr

private theorem exp_neg_le_one_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have hsum := Real.sum_le_exp_of_nonneg hx0 3
  have h3 : (∑ i ∈ Finset.range 3, x ^ i / (i.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
  rw [h3] at hsum
  have hprod : 1 ≤ (1 - x / 2) * (1 + x + x ^ 2 / 2) := by
    have : (1 - x / 2) * (1 + x + x ^ 2 / 2) - 1 = x / 2 * (1 - x ^ 2 / 2) := by ring
    have hsq : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
    nlinarith only [this, hx0, hsq]
  have h1 : 1 ≤ (1 - x / 2) * Real.exp x :=
    hprod.trans (mul_le_mul_of_nonneg_left hsum (by linarith))
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos x)]
  linarith

/-- **Appendix A, Part 1** (`main.tex:574-600`): Langberg's planted-IS hypergraph
`plantedIndepHypergraph q A` is `ε`-far from having a `ρ n`-independent set whenever
`δ = 4 (q - 1)! ε / ρ^q` satisfies `q * δ ≤ 1`, `q ≤ δ ρ n / 4`, and `|A| ≤ (1 - δ) ρ n`. -/
theorem plantedIndepHypergraph_isFarFromRhoIndep {q : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hq : 2 ≤ q) {ρ ε : ℝ} (hρ0 : 0 < ρ) (hε0 : 0 < ε) (hV : 0 < Fintype.card V)
    (A : Finset V)
    (hδ_small : (q : ℝ) * (4 * ((q - 1).factorial : ℝ) * ε / ρ ^ q) ≤ 1)
    (hq_small : (q : ℝ) ≤ (4 * ((q - 1).factorial : ℝ) * ε / ρ ^ q) * ρ * (Fintype.card V : ℝ) / 4)
    (hA_card : (A.card : ℝ) ≤
      (1 - 4 * ((q - 1).factorial : ℝ) * ε / ρ ^ q) * ρ * (Fintype.card V : ℝ)) :
    IsFarFromRhoIndep (plantedIndepHypergraph q A) ρ ε := by
  rw [isFarFromRhoIndep_iff_forall_induce]
  intro S hS_ge
  set n := Fintype.card V
  set δ : ℝ := 4 * ((q - 1).factorial : ℝ) * ε / ρ ^ q
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hV
  have hρn_pos : 0 < ρ * (n : ℝ) := mul_pos hρ0 hn_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_fac_pos : (0 : ℝ) < (q.factorial : ℝ) := by positivity
  have hq_fac_eq : (q.factorial : ℝ) = (q : ℝ) * ((q - 1).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q by omega)
    rw [add_comm 1 k, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hδ0 : 0 ≤ δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by nlinarith only [hq2, hδ0, hδ_small]
  have hq_le_ρn : (q : ℝ) ≤ ρ * (n : ℝ) := by nlinarith only [hδ_le_half, hq_small, hρn_pos]
  have hq_le_S : q ≤ S.card := by
    have : (q : ℝ) ≤ (S.card : ℝ) := hq_le_ρn.trans hS_ge
    exact_mod_cast this
  rw [card_edges_induce_plantedIndepHypergraph]
  have hsub_le : (S ∩ A).card.choose q ≤ S.card.choose q :=
    Nat.choose_le_choose q (card_le_card inter_subset_left)
  rw [Nat.cast_sub hsub_le]
  -- Lower bound on choose |S| q
  have hS_lb : (ρ * (n : ℝ)) ^ q / (q.factorial : ℝ) * (1 - (q : ℝ) / (ρ * (n : ℝ))) ^ q ≤
      (S.card.choose q : ℝ) := by
    have h1 := pow_sub_div_factorial_le_choose S.card q hq_le_S
    have h2 : (ρ * (n : ℝ) - (q : ℝ)) ^ q ≤ ((S.card : ℝ) - (q : ℝ)) ^ q :=
      pow_le_pow_left₀ (by linarith) (by linarith) q
    have h3 : (ρ * (n : ℝ) - (q : ℝ)) ^ q / (q.factorial : ℝ) ≤ (S.card.choose q : ℝ) :=
      (div_le_div_of_nonneg_right h2 hq_fac_pos.le).trans h1
    have hrew : (ρ * (n : ℝ)) ^ q / (q.factorial : ℝ) * (1 - (q : ℝ) / (ρ * (n : ℝ))) ^ q =
        (ρ * (n : ℝ) - (q : ℝ)) ^ q / (q.factorial : ℝ) := by
      rw [div_mul_eq_mul_div, ← mul_pow]
      congr 2
      field_simp [hρn_pos.ne']
    linarith
  -- Upper bound on choose |S ∩ A| q
  have hSA_ub : ((S ∩ A).card.choose q : ℝ) ≤
      (ρ * (n : ℝ)) ^ q / (q.factorial : ℝ) * (1 - δ) ^ q := by
    have h1 := choose_le_pow_div_factorial (S ∩ A).card q
    have hSA_le : ((S ∩ A).card : ℝ) ≤ (1 - δ) * (ρ * (n : ℝ)) := by
      have : ((S ∩ A).card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast card_le_card inter_subset_right
      linarith
    have h2 : ((S ∩ A).card : ℝ) ^ q ≤ ((1 - δ) * (ρ * (n : ℝ))) ^ q :=
      pow_le_pow_left₀ (by positivity) hSA_le q
    have h3 : ((S ∩ A).card.choose q : ℝ) ≤
        ((1 - δ) * (ρ * (n : ℝ))) ^ q / (q.factorial : ℝ) :=
      h1.trans (div_le_div_of_nonneg_right h2 hq_fac_pos.le)
    have hrew : ((1 - δ) * (ρ * (n : ℝ))) ^ q / (q.factorial : ℝ) =
        (ρ * (n : ℝ)) ^ q / (q.factorial : ℝ) * (1 - δ) ^ q := by
      rw [mul_pow]; ring
    linarith
  -- Bernoulli lower bound: (1 - q / (ρ n))^q ≥ 1 - q^2 / (ρ n)
  have hbern : 1 - (q : ℝ) ^ 2 / (ρ * (n : ℝ)) ≤ (1 - (q : ℝ) / (ρ * (n : ℝ))) ^ q := by
    have hbase : -2 ≤ -((q : ℝ) / (ρ * (n : ℝ))) := by
      have : (q : ℝ) / (ρ * (n : ℝ)) ≤ 1 := (div_le_one hρn_pos).mpr hq_le_ρn
      linarith
    have hb := one_add_mul_le_pow hbase q
    have h1 : 1 + (q : ℝ) * (-((q : ℝ) / (ρ * (n : ℝ)))) = 1 - (q : ℝ) ^ 2 / (ρ * (n : ℝ)) := by
      ring
    have h2 : 1 + -((q : ℝ) / (ρ * (n : ℝ))) = 1 - (q : ℝ) / (ρ * (n : ℝ)) := by ring
    rw [h1, h2] at hb
    exact hb
  -- Exponential upper bound: (1 - δ)^q ≤ exp (-q δ) ≤ 1 - q δ / 2
  have hexp_ub : (1 - δ) ^ q ≤ 1 - (q : ℝ) * δ / 2 := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by
      linarith [Real.add_one_le_exp (-δ)]
    have h2 : (1 - δ) ^ q ≤ (Real.exp (-δ)) ^ q :=
      pow_le_pow_left₀ (by linarith) h1 q
    have h3 : (Real.exp (-δ)) ^ q = Real.exp (-((q : ℝ) * δ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h4 : Real.exp (-((q : ℝ) * δ)) ≤ 1 - ((q : ℝ) * δ) / 2 :=
      exp_neg_le_one_sub_half (by positivity) hδ_small
    linarith
  -- Combine: diff ≥ ((ρ n)^q / q!) * (δ q / 4) = ε n^q
  have hbracket : δ * (q : ℝ) / 4 ≤
      (1 - (q : ℝ) / (ρ * (n : ℝ))) ^ q - (1 - δ) ^ q := by
    have hq2_le : (q : ℝ) ^ 2 / (ρ * (n : ℝ)) ≤ δ * (q : ℝ) / 4 := by
      rw [div_le_iff₀ hρn_pos]
      have hmul := mul_le_mul_of_nonneg_left hq_small hq_pos.le
      linarith [show (q : ℝ) * (δ * ρ * (n : ℝ) / 4) = δ * (q : ℝ) / 4 * (ρ * (n : ℝ)) by ring]
    linarith
  have hfactor : (ρ * (n : ℝ)) ^ q / (q.factorial : ℝ) * (δ * (q : ℝ) / 4) =
      ε * (n : ℝ) ^ q := by
    dsimp [δ]
    rw [mul_pow, hq_fac_eq]
    have hρq : ρ ^ q ≠ 0 := (pow_pos hρ0 q).ne'
    have hqm1 : ((q - 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hρq, hq_pos.ne', hqm1]
  have hmul := mul_le_mul_of_nonneg_left hbracket
    (show 0 ≤ (ρ * (n : ℝ)) ^ q / (q.factorial : ℝ) by positivity)
  linarith

/-! ### Part 2: Remark 1 — Near-Tightness of Lemma 1 (`main.tex:466-473`) -/

private theorem cappedMaxDeg_plantedIndepHypergraph_eq {r : ℕ} (hr : 1 ≤ r)
    {V : Type*} [Fintype V] [LinearOrder V] (A C : Finset V) (cap : ℕ)
    (hcap1 : 1 ≤ cap) (hCA : cap ≤ (C \ A).card) {u : V} (hu : u ∈ C) :
    cappedMaxDeg (plantedIndepHypergraph (r + 1) A) C cap u = (cap - 1).choose r := by
  apply le_antisymm
  · apply cappedMaxDeg_le_of_forall
    intro D _ hDcard
    by_cases huD : u ∈ D
    · have h1 := degree_induce_le_choose (plantedIndepHypergraph (r + 1) A) D huD
      rw [Nat.add_sub_cancel] at h1
      exact h1.trans (Nat.choose_le_choose r (Nat.sub_le_sub_right hDcard 1))
    · have h0 : ((plantedIndepHypergraph (r + 1) A).induce D).degree u = 0 := by
        rw [UniformHypergraph.degree_def, card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heD, hue⟩ := UniformHypergraph.mem_incEdges_iff.mp he
        exact huD ((UniformHypergraph.mem_induce_edges_iff.mp heD).2 hue)
      omega
  · have her_card : cap - 1 ≤ ((C \ A).erase u).card := by
      by_cases huCA : u ∈ C \ A
      · rw [card_erase_of_mem huCA]; omega
      · rw [erase_eq_of_notMem huCA]; omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq her_card
    have huB : u ∉ B := fun h ↦ (mem_erase.mp (hBsub h)).1 rfl
    set D := insert u B
    have hDC : D ⊆ C := insert_subset hu (hBsub.trans ((erase_subset u _).trans sdiff_subset))
    have hDcard : D.card ≤ cap := by
      rw [card_insert_of_notMem huB, hBcard]; omega
    have hdeg_ge : (cap - 1).choose r ≤ ((plantedIndepHypergraph (r + 1) A).induce D).degree u := by
      rw [UniformHypergraph.degree_def]
      have hmap_sub : (B.powersetCard r).image (insert u) ⊆
          ((plantedIndepHypergraph (r + 1) A).induce D).incEdges u := by
        intro e he
        obtain ⟨f, hf, rfl⟩ := mem_image.mp he
        obtain ⟨hfB, hfcard⟩ := mem_powersetCard.mp hf
        have huf : u ∉ f := fun h ↦ huB (hfB h)
        have hfne : f.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x, hxf⟩ := hfne
        have hxnotA : x ∉ A := (mem_sdiff.mp (erase_subset u _ (hBsub (hfB hxf)))).2
        have hnotA : ¬ insert u f ⊆ A := fun hsub ↦ hxnotA (hsub (mem_insert_of_mem hxf))
        have hcard : (insert u f).card = r + 1 := by rw [card_insert_of_notMem huf, hfcard]
        have hedge : insert u f ∈ (plantedIndepHypergraph (r + 1) A).edges :=
          mem_edges_plantedIndepHypergraph.mpr ⟨hcard, hnotA⟩
        have hsubD : insert u f ⊆ D := insert_subset_insert u hfB
        exact UniformHypergraph.mem_incEdges_iff.mpr
          ⟨UniformHypergraph.mem_induce_edges_iff.mpr ⟨hedge, hsubD⟩, mem_insert_self u f⟩
      have hinj : Set.InjOn (insert u) (B.powersetCard r : Set (Finset V)) := by
        intro f₁ hf₁ f₂ hf₂ heq
        have hu1 : u ∉ f₁ := fun h ↦ huB ((mem_powersetCard.mp hf₁).1 h)
        have hu2 : u ∉ f₂ := fun h ↦ huB ((mem_powersetCard.mp hf₂).1 h)
        have h1 := congrArg (fun s ↦ s.erase u) heq
        simpa [erase_insert hu1, erase_insert hu2] using h1
      calc
        (cap - 1).choose r = (B.powersetCard r).card := by rw [card_powersetCard, hBcard]
        _ = ((B.powersetCard r).image (insert u)).card := (card_image_of_injOn hinj).symm
        _ ≤ (((plantedIndepHypergraph (r + 1) A).induce D).incEdges u).card :=
          card_le_card hmap_sub
    exact hdeg_ge.trans (degree_induce_le_cappedMaxDeg _ hDC hDcard u)

/-- **Remark 1 (Near-Tightness of Lemma 1)** (`main.tex:466-473`): for all `ρ ∈ (0, 1)`, on the
planted-IS hypergraph `H = plantedIndepHypergraph (r + 1) A` with
`|A| = ⌊(1 - 4 r! ε / ρ^(r + 1)) ρ n⌋₊` (which is `ε`-far from having a `ρ n`-independent set),
running Algorithm 1 on `I = A` with `cap = ⌈ρ n⌉₊` satisfies
`|C_t(A)| ≥ (ρ - 16 r! ε t / ρ^(r - 1)) * n` for every `t` with `(r * t : ℝ) ≤ 4 r! ε n / ρ^r - 1`
(covering both regimes `t < 1 / (2 ρ)` and `t ≥ 1 / (2 ρ)`). -/
theorem containerLemma_tightness_example {r n : ℕ} (hr : 1 ≤ r) {ρ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hn : 0 < n)
    (hδ_small : ((r + 1 : ℕ) : ℝ) * (4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) ≤ 1)
    (hq_small : ((r + 1 : ℕ) : ℝ) ≤
      (4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ) / 4)
    (hr_small : 10 * ((r + 1 : ℕ) : ℝ) ≤ ρ * (n : ℝ)) :
    ∃ (H : UniformHypergraph (r + 1) (Fin n)) (I : Finset (Fin n)),
      IsFarFromRhoIndep H ρ ε ∧
      H.IsStrongIndep I ∧
      ∀ t : ℕ, ((r * t : ℕ) : ℝ) ≤ 4 * (r.factorial : ℝ) * ε * (n : ℝ) / ρ ^ r - 1 →
        (ρ - 16 * (r.factorial : ℝ) * ε * (t : ℝ) / ρ ^ (r - 1)) * (n : ℝ) ≤
          ((containerSet H ⌈ρ * (n : ℝ)⌉₊ I t).card : ℝ) := by
  set δ : ℝ := 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hρn_pos : 0 < ρ * (n : ℝ) := mul_pos hρ0 hn_pos
  have hδ0 : 0 ≤ δ := by positivity
  have hq2 : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r + 1 by omega)
  have hδ_le_half : δ ≤ 1 / 2 := by nlinarith only [hq2, hδ0, hδ_small]
  set kA : ℕ := ⌊(1 - δ) * ρ * (n : ℝ)⌋₊
  have hkA_le_n : kA ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    apply Nat.floor_le_of_le
    have h1m : (1 - δ) * ρ ≤ ρ := by nlinarith only [hδ0, hρ0]
    nlinarith only [h1m, hρ1, hn_pos]
  obtain ⟨A, _, hA_card⟩ := Finset.exists_subset_card_eq hkA_le_n
  set H := plantedIndepHypergraph (r + 1) A
  have hfar : IsFarFromRhoIndep H ρ ε := by
    apply plantedIndepHypergraph_isFarFromRhoIndep (by omega : 2 ≤ r + 1) hρ0 hε0
      (by simpa using hn) A
    · simpa [Nat.add_sub_cancel] using hδ_small
    · simpa [Nat.add_sub_cancel] using hq_small
    · rw [hA_card, Fintype.card_fin]
      simpa [Nat.add_sub_cancel, δ] using Nat.floor_le (show 0 ≤ (1 - δ) * ρ * (n : ℝ) by
        nlinarith only [hδ_le_half, hρn_pos])
  have hI : H.IsStrongIndep A := isStrongIndep_plantedIndepHypergraph_self A
  refine ⟨H, A, hfar, hI, fun t ht_small ↦ ?_⟩
  set cap : ℕ := ⌈ρ * (n : ℝ)⌉₊
  have hcap_ge1 : 1 ≤ cap := by
    have h1 : (1 : ℝ) ≤ ρ * (n : ℝ) := by nlinarith only [hq2, hr_small]
    exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have hc := Nat.le_ceil (ρ * (n : ℝ))
      rw [show ⌈ρ * (n : ℝ)⌉₊ = 0 from h0, Nat.cast_zero] at hc
      linarith
  have hcap_lt : (cap : ℝ) < ρ * (n : ℝ) + 1 := Nat.ceil_lt_add_one hρn_pos.le
  have hδρn_eq : 4 * (r.factorial : ℝ) * ε * (n : ℝ) / ρ ^ r = δ * ρ * (n : ℝ) := by
    dsimp [δ]
    rw [pow_succ]
    have hρr : ρ ^ r ≠ 0 := (pow_pos hρ0 r).ne'
    field_simp [hρ0.ne', hρr]
  have hδρn_ge : 4 * ((r + 1 : ℕ) : ℝ) ≤ δ * ρ * (n : ℝ) := by
    dsimp [δ]
    linarith [hq_small]
  by_cases ht_regime : (t : ℝ) < 1 / (2 * ρ)
  · -- Regime 1: t < 1 / (2 ρ)
    by_cases ht0 : t = 0
    · subst ht0
      rw [containerSet_zero, card_univ, Fintype.card_fin]
      simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero]
      nlinarith only [hρ1, hn_pos]
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have h2ρt_lt : 2 * ρ * (t : ℝ) < 1 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ρ)).mp ht_regime
      linarith
    have hρ_half : ρ < 1 / 2 := by
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
      nlinarith only [hρ0, ht_ge1, h2ρt_lt]
    have hloss_ind : ∀ j : ℕ, j ≤ t →
        n - j * (cap + r) ≤ (containerSet H cap A j).card := by
      intro j hj
      induction j with
      | zero => simp [containerSet_zero]
      | succ j ih =>
        have hprev := ih (Nat.le_of_succ_le hj)
        set Cj := containerSet H cap A j
        have hj1_le_t : (j + 1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hj
        have h2ρj1 : 2 * ρ * ((j + 1 : ℕ) : ℝ) < 1 := by
          push_cast
          nlinarith only [hρ0, hj1_le_t, h2ρt_lt]
        have hA_le : (A.card : ℝ) ≤ (1 - δ) * ρ * (n : ℝ) := by
          rw [hA_card]; exact Nat.floor_le (by nlinarith only [hδ_le_half, hρn_pos])
        have hj_cap_le_n : j * (cap + r) ≤ n := by
          have hr_pos_n : (r + 1 : ℝ) ≤ ρ * (n : ℝ) / 10 := by
            push_cast at hr_small ⊢; linarith
          have hj_mul : ((j * (cap + r) : ℕ) : ℝ) ≤ (n : ℝ) := by
            push_cast
            have hcapr : (cap : ℝ) + (r : ℝ) ≤ ρ * (n : ℝ) + ((r : ℝ) + 1) := by linarith
            have hj_le : (j : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hj)
            have hjρ : (j : ℝ) * ρ * (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
              have : 2 * ρ * (j : ℝ) ≤ 1 := by nlinarith only [hρ0, hj_le, h2ρt_lt]
              nlinarith only [this, hn_pos]
            have hjr : (j : ℝ) * ((r : ℝ) + 1) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
              have h1 : (j : ℝ) * ((r : ℝ) + 1) ≤ (j : ℝ) * (ρ * (n : ℝ) / 10) :=
                mul_le_mul_of_nonneg_left hr_pos_n (Nat.cast_nonneg j)
              nlinarith only [h1, hjρ]
            have hn_ge20 : (20 : ℝ) ≤ (n : ℝ) := by
              have : (20 : ℝ) ≤ ρ * (n : ℝ) := by nlinarith only [hq2, hr_small]
              nlinarith only [this, hρ1, hn_pos]
            nlinarith only [hcapr, hjρ, hjr, hn_ge20]
          exact_mod_cast hj_mul
        have hCA_ge : cap ≤ (Cj \ A).card := by
          have h1 : Cj.card - A.card ≤ (Cj \ A).card := by
            have : Cj.card ≤ (Cj \ A).card + A.card := by
              have hsub : Cj ⊆ (Cj \ A) ∪ A := fun x hx ↦
                if hxA : x ∈ A then mem_union_right _ hxA
                else mem_union_left _ (mem_sdiff.mpr ⟨hx, hxA⟩)
              exact (card_le_card hsub).trans (card_union_le _ _)
            omega
          have hbound : (j * (cap + r) : ℝ) + (A.card : ℝ) + (cap : ℝ) ≤ (n : ℝ) := by
            by_cases hj0 : j = 0
            · subst hj0
              simp only [CharP.cast_eq_zero, zero_mul, zero_add]
              have hδ8 : (8 : ℝ) ≤ δ * ρ * (n : ℝ) := by linarith [hq2, hδρn_ge]
              nlinarith only [hA_le, hcap_lt, hδ8, hρ_half, hn_pos]
            · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
              have hj_ge2 : (2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j + 1)
              have hρ_quarter : ρ < 1 / 4 := by
                push_cast at h2ρj1 hj_ge2
                nlinarith only [hρ0, h2ρj1, hj_ge2]
              have hj1ρn : ((j + 1 : ℕ) : ℝ) * ρ * (n : ℝ) < (1 / 2 : ℝ) * (n : ℝ) := by
                nlinarith only [h2ρj1, hn_pos]
              have hr_pos_n : (r : ℝ) + 1 ≤ ρ * (n : ℝ) / 10 := by
                push_cast at hr_small; linarith
              have hjr : (j : ℝ) * ((r : ℝ) + 1) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
                have h1 : (j : ℝ) * ((r : ℝ) + 1) ≤ (j : ℝ) * (ρ * (n : ℝ) / 10) :=
                  mul_le_mul_of_nonneg_left hr_pos_n (Nat.cast_nonneg j)
                have hjρ : (j : ℝ) * ρ * (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
                  have hj_le : (j : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hj)
                  have : 2 * ρ * (j : ℝ) ≤ 1 := by nlinarith only [hρ0, hj_le, h2ρt_lt]
                  nlinarith only [this, hn_pos]
                nlinarith only [h1, hjρ]
              have hn_ge20 : (20 : ℝ) ≤ (n : ℝ) := by
                have : (20 : ℝ) ≤ ρ * (n : ℝ) := by nlinarith only [hq2, hr_small]
                nlinarith only [this, hρ1, hn_pos]
              have hA_le_ρn : (A.card : ℝ) ≤ ρ * (n : ℝ) := by
                nlinarith only [hA_le, hδ0, hρn_pos]
              push_cast at hj1ρn ⊢
              nlinarith only [hcap_lt, hj1ρn, hρ_quarter, hn_pos, hjr, hn_ge20, hA_le_ρn]
          have hCj_ge : (n : ℝ) - (j * (cap + r) : ℝ) ≤ (Cj.card : ℝ) := by
            have hprev_r : ((n - j * (cap + r) : ℕ) : ℝ) ≤ (Cj.card : ℝ) := by exact_mod_cast hprev
            rw [Nat.cast_sub hj_cap_le_n] at hprev_r
            push_cast at hprev_r
            exact hprev_r
          have hA_le_Cj : A.card ≤ Cj.card := by
            have : (A.card : ℝ) ≤ (Cj.card : ℝ) := by
              have : 0 ≤ (cap : ℝ) := Nat.cast_nonneg cap
              linarith
            exact_mod_cast this
          have h3 : cap ≤ Cj.card - A.card := by
            have : (cap : ℝ) ≤ ((Cj.card - A.card : ℕ) : ℝ) := by
              rw [Nat.cast_sub hA_le_Cj]
              linarith
            exact_mod_cast this
          exact h3.trans h1
        have hrt_lt_A : r * (j + 1) ≤ A.card := by
          have h1 : ((r * (j + 1) : ℕ) : ℝ) ≤ ((r * t : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_left r hj
          have h3 : (1 - δ) * ρ * (n : ℝ) - 1 < (A.card : ℝ) := by
            rw [hA_card]; exact Nat.sub_one_lt_floor _
          have h4 : ((r * (j + 1) : ℕ) : ℝ) < (A.card : ℝ) := by
            nlinarith only [h1, ht_small, hδρn_eq, h3, hδ_le_half, hρn_pos]
          exact_mod_cast h4.le
        have hstep_drop : Cj.card - (cap + r) ≤ (containerSet H cap A (j + 1)).card :=
          containerSet_succ_card_ge_of_cappedMaxDeg_const hr H cap hI hrt_lt_A
            (fun w hw ↦ cappedMaxDeg_plantedIndepHypergraph_eq hr A Cj cap hcap_ge1 hCA_ge hw)
        have hstep_arith : n - (j + 1) * (cap + r) ≤ Cj.card - (cap + r) := by
          rw [Nat.succ_mul]; omega
        exact hstep_arith.trans hstep_drop
    have ht_mul_le_n : t * (cap + r) ≤ n := by
      have hr_pos_n : (r : ℝ) + 1 ≤ ρ * (n : ℝ) / 10 := by
        push_cast at hr_small; linarith
      have ht_mul : ((t * (cap + r) : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast
        have hcapr : (cap : ℝ) + (r : ℝ) ≤ ρ * (n : ℝ) + ((r : ℝ) + 1) := by linarith
        have htρ : (t : ℝ) * ρ * (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
          nlinarith only [h2ρt_lt, hn_pos]
        have htr : (t : ℝ) * ((r : ℝ) + 1) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
          have h1 : (t : ℝ) * ((r : ℝ) + 1) ≤ (t : ℝ) * (ρ * (n : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left hr_pos_n (Nat.cast_nonneg t)
          nlinarith only [h1, htρ]
        nlinarith only [hcapr, htρ, htr]
      exact_mod_cast ht_mul
    have hCt_ge : (n : ℝ) - (t : ℝ) * (ρ * (n : ℝ) + ((r : ℝ) + 1)) ≤
        ((containerSet H cap A t).card : ℝ) := by
      have h1 : ((n - t * (cap + r) : ℕ) : ℝ) ≤ ((containerSet H cap A t).card : ℝ) := by
        exact_mod_cast hloss_ind t le_rfl
      rw [Nat.cast_sub ht_mul_le_n] at h1
      push_cast at h1
      have hcapr : (cap : ℝ) + (r : ℝ) ≤ ρ * (n : ℝ) + ((r : ℝ) + 1) := by linarith
      have hmul : (t : ℝ) * ((cap : ℝ) + (r : ℝ)) ≤
          (t : ℝ) * (ρ * (n : ℝ) + ((r : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hcapr (Nat.cast_nonneg t)
      linarith
    by_cases ht1_eq : t = 1
    · subst ht1_eq
      simp only [Nat.cast_one, one_mul, mul_one] at hCt_ge ⊢
      by_cases hρq : ρ ≤ 1 / 4
      · have hr_le : (r : ℝ) + 1 ≤ ρ * (n : ℝ) / 10 := by
          push_cast at hr_small; linarith
        have hsub_nn : 0 ≤ (16 * (r.factorial : ℝ) * ε / ρ ^ (r - 1)) * (n : ℝ) := by
          positivity
        nlinarith only [hCt_ge, hρq, hr_le, hsub_nn, hρ0, hn_pos]
      · have hρq : 1 / 4 < ρ := lt_of_not_ge hρq
        have hpow : ρ ^ r = ρ ^ (r - 1) * ρ := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
          rw [add_comm 1 k, Nat.add_sub_cancel, pow_succ]
        have h16_eq : (16 * (r.factorial : ℝ) * ε / ρ ^ (r - 1)) * (n : ℝ) =
            4 * ρ * (δ * ρ * (n : ℝ)) := by
          rw [← hδρn_eq, hpow]
          have hρrm1 : ρ ^ (r - 1) ≠ 0 := (pow_pos hρ0 (r - 1)).ne'
          field_simp [hρ0.ne', hρrm1]
          ring
        have h16_ge : (r : ℝ) + 1 ≤ (16 * (r.factorial : ℝ) * ε / ρ ^ (r - 1)) * (n : ℝ) := by
          rw [h16_eq]
          have h4r : 4 * ((r : ℝ) + 1) ≤ δ * ρ * (n : ℝ) := by
            push_cast at hδρn_ge; exact hδρn_ge
          have h1 : 1 * (4 * ((r : ℝ) + 1)) ≤ (4 * ρ) * (4 * ((r : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have h2 : (4 * ρ) * (4 * ((r : ℝ) + 1)) ≤ (4 * ρ) * (δ * ρ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h4r (by positivity)
          linarith
        nlinarith only [hCt_ge, h16_ge, hρ0, hρ_half, hn_pos]
    · have ht2 : 2 ≤ t := by omega
      have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      have hρ_quarter : ρ < 1 / 4 := by nlinarith only [hρ0, ht_ge2, h2ρt_lt]
      have htρ : (t : ℝ) * ρ * (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
        nlinarith only [h2ρt_lt, hn_pos]
      have hr_pos_n : (r : ℝ) + 1 ≤ ρ * (n : ℝ) / 10 := by
        push_cast at hr_small; linarith
      have htr : (t : ℝ) * ((r : ℝ) + 1) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
        have h1 : (t : ℝ) * ((r : ℝ) + 1) ≤ (t : ℝ) * (ρ * (n : ℝ) / 10) :=
          mul_le_mul_of_nonneg_left hr_pos_n (Nat.cast_nonneg t)
        nlinarith only [h1, htρ]
      have hCt_ρn : ρ * (n : ℝ) ≤ ((containerSet H cap A t).card : ℝ) := by
        have hmul : (t : ℝ) * (ρ * (n : ℝ) + ((r : ℝ) + 1)) =
            (t : ℝ) * ρ * (n : ℝ) + (t : ℝ) * ((r : ℝ) + 1) := by ring
        nlinarith only [hCt_ge, hmul, htρ, htr, hρ_quarter, hn_pos]
      have hsub_nn : 0 ≤ (16 * (r.factorial : ℝ) * ε * (t : ℝ) / ρ ^ (r - 1)) * (n : ℝ) := by
        positivity
      linarith [show (ρ - 16 * (r.factorial : ℝ) * ε * (t : ℝ) / ρ ^ (r - 1)) * (n : ℝ) =
        ρ * (n : ℝ) - (16 * (r.factorial : ℝ) * ε * (t : ℝ) / ρ ^ (r - 1)) * (n : ℝ) by ring]
  · -- Regime 2: 1 / (2 ρ) ≤ t, use A \ F_t(A) ⊆ C_t(A)
    have ht_ge : 1 / (2 * ρ) ≤ (t : ℝ) := le_of_not_gt ht_regime
    have h2ρt : 1 ≤ 2 * ρ * (t : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ρ)).mp ht_ge
      linarith
    have hinv := containerState_invariants hr H cap hI t
    have hF_le : (containerFingerprint H cap A t).card ≤ r * t := by
      by_cases hrt : r * t ≤ A.card
      · rw [hinv.2.2.2.1 hrt]
      · rw [(hinv.2.2.2.2 (lt_of_not_ge hrt)).1]; omega
    have hCt_ge_nat : A.card - r * t ≤ (containerSet H cap A t).card := by
      have h1 : (A \ containerFingerprint H cap A t).card ≤ (containerSet H cap A t).card :=
        card_le_card hinv.2.1
      rw [card_sdiff_of_subset hinv.1] at h1
      omega
    have hA_gt : (1 - δ) * ρ * (n : ℝ) - 1 < (A.card : ℝ) := by
      rw [hA_card]; exact Nat.sub_one_lt_floor _
    have hrt_le_A : r * t ≤ A.card := by
      have : ((r * t : ℕ) : ℝ) < (A.card : ℝ) := by
        nlinarith only [ht_small, hA_gt, hδρn_eq, hδ_le_half, hρn_pos]
      exact_mod_cast this.le
    have hCt_ge1 : ρ * (n : ℝ) - 8 * (r.factorial : ℝ) * ε * (n : ℝ) / ρ ^ r ≤
        ((containerSet H cap A t).card : ℝ) := by
      have h1 : ((A.card - r * t : ℕ) : ℝ) ≤ ((containerSet H cap A t).card : ℝ) := by
        exact_mod_cast hCt_ge_nat
      rw [Nat.cast_sub hrt_le_A] at h1
      have hA_exp : ρ * (n : ℝ) - δ * ρ * (n : ℝ) - 1 < (A.card : ℝ) := by linarith
      have h8 : 8 * (r.factorial : ℝ) * ε * (n : ℝ) / ρ ^ r =
          2 * (4 * (r.factorial : ℝ) * ε * (n : ℝ) / ρ ^ r) := by ring
      linarith only [h1, hA_exp, ht_small, hδρn_eq, h8]
    have h8_le_16 : 8 * (r.factorial : ℝ) * ε * (n : ℝ) / ρ ^ r ≤
        (16 * (r.factorial : ℝ) * ε * (t : ℝ) / ρ ^ (r - 1)) * (n : ℝ) := by
      have hpow : ρ ^ r = ρ ^ (r - 1) * ρ := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
        rw [add_comm 1 k, Nat.add_sub_cancel, pow_succ]
      have hrew : (16 * (r.factorial : ℝ) * ε * (t : ℝ) / ρ ^ (r - 1)) * (n : ℝ) =
          (8 * (r.factorial : ℝ) * ε * (n : ℝ) / ρ ^ r) * (2 * ρ * (t : ℝ)) := by
        rw [hpow]
        have hρrm1 : ρ ^ (r - 1) ≠ 0 := (pow_pos hρ0 (r - 1)).ne'
        field_simp [hρ0.ne', hρrm1]
        ring
      rw [hrew]
      have hpos : 0 ≤ 8 * (r.factorial : ℝ) * ε * (n : ℝ) / ρ ^ r := by positivity
      nlinarith only [hpos, h2ρt]
    linarith [show (ρ - 16 * (r.factorial : ℝ) * ε * (t : ℝ) / ρ ^ (r - 1)) * (n : ℝ) =
      ρ * (n : ℝ) - (16 * (r.factorial : ℝ) * ε * (t : ℝ) / ρ ^ (r - 1)) * (n : ℝ) by ring]

/-! ### Part 4: Sharp Repaired Appendix A Lower Bound (`main.tex:560-615`) -/

/-- Pure hypergeometric upper-tail helper for the repaired Appendix A lower bound. -/
private theorem appendix_lowerBound_hypergeom_tail {n kA s : ℕ} {ρ δ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hn : 20 ≤ n) (hkA_le : kA ≤ n) (hs_le_n : s ≤ n)
    (hδ0 : 0 ≤ δ) (hδ_le_eighth : δ ≤ 1 / 8) (hρn_ge8 : 8 ≤ ρ * (n : ℝ))
    (hkA_eq : kA = ⌊(1 - δ) * ρ * (n : ℝ)⌋₊)
    (hKm : 10 * s ≤ n - kA)
    (hs_var_big : 10000 ≤ ρ * (1 - ρ) * (s : ℝ))
    (hδρs : δ * ρ * (s : ℝ) ≤ 2 * Real.sqrt (ρ * (1 - ρ) * (s : ℝ)))
    (hs_n_corr : (19 / 20 : ℝ) ≤ ((n : ℝ) - (s : ℝ)) / ((n : ℝ) - 1))
    (hn_ge_15ρs : 2 * ρ * (s : ℝ) + 2 + Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) < (kA : ℝ)) :
    (3 / 20 : ℝ) * Real.exp (-25) ≤
      (hypergeometricMeasure n kA s).real {k : ℕ | ⌈ρ * (s : ℝ)⌉₊ ≤ k} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hρn_pos : 0 < ρ * (n : ℝ) := mul_pos hρ0 hn_pos
  set thresh : ℕ := ⌈ρ * (s : ℝ)⌉₊
  set v : ℝ := variance id ((hypergeometricMeasure n kA s).map (Nat.cast : ℕ → ℝ))
  set σ : ℝ := Real.sqrt v
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    by_contra hle
    have h0 : (s : ℝ) = 0 := le_antisymm (le_of_not_gt hle) (Nat.cast_nonneg s)
    rw [h0, mul_zero] at hs_var_big
    linarith
  have hkA_gt : (3 / 4 : ℝ) * ρ * (n : ℝ) ≤ (kA : ℝ) := by
    have h1 : (1 - δ) * ρ * (n : ℝ) - 1 < (kA : ℝ) := by rw [hkA_eq]; exact Nat.sub_one_lt_floor _
    nlinarith only [h1, hρn_ge8, hδ_le_eighth, hρn_pos]
  have hkA_le_ρn : (kA : ℝ) ≤ ρ * (n : ℝ) := by
    have h1 : (kA : ℝ) ≤ (1 - δ) * ρ * (n : ℝ) := by
      rw [hkA_eq]; exact Nat.floor_le (by nlinarith only [hδ_le_eighth, hρn_pos])
    nlinarith only [h1, hδ0, hρn_pos]
  have h1mp_nn : 0 ≤ 1 - (kA : ℝ) / (n : ℝ) := by
    have : (kA : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkA_le)
    linarith
  have hv_ge : (7 / 10 : ℝ) * (ρ * (1 - ρ) * (s : ℝ)) ≤ v := by
    rw [show v = variance id _ from rfl, variance_id_map_cast_hypergeometricMeasure hkA_le hs_le_n]
    have hp_ge : (3 / 4 : ℝ) * ρ ≤ (kA : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]; linarith
    have h1mp_ge : 1 - ρ ≤ 1 - (kA : ℝ) / (n : ℝ) := by
      have : (kA : ℝ) / (n : ℝ) ≤ ρ := (div_le_iff₀ hn_pos).mpr hkA_le_ρn
      linarith
    have hprod1 : (3 / 4 : ℝ) * ρ * (1 - ρ) ≤ ((kA : ℝ) / (n : ℝ)) * (1 - (kA : ℝ) / (n : ℝ)) :=
      mul_le_mul hp_ge h1mp_ge (by linarith) (by positivity)
    have hprod2 : (s : ℝ) * ((3 / 4 : ℝ) * ρ * (1 - ρ)) * (19 / 20 : ℝ) ≤
        (s : ℝ) * ((kA : ℝ) / (n : ℝ)) * (1 - (kA : ℝ) / (n : ℝ)) *
          (((n : ℝ) - (s : ℝ)) / ((n : ℝ) - 1)) := by
      have h1 : (s : ℝ) * ((3 / 4 : ℝ) * ρ * (1 - ρ)) ≤
          (s : ℝ) * ((kA : ℝ) / (n : ℝ)) * (1 - (kA : ℝ) / (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hprod1 hs_pos.le
        linarith only [this, show (s : ℝ) * (((kA : ℝ) / (n : ℝ)) * (1 - (kA : ℝ) / (n : ℝ))) =
          (s : ℝ) * ((kA : ℝ) / (n : ℝ)) * (1 - (kA : ℝ) / (n : ℝ)) by ring]
      have h1_nn : 0 ≤ (s : ℝ) * ((kA : ℝ) / (n : ℝ)) * (1 - (kA : ℝ) / (n : ℝ)) :=
        mul_nonneg (mul_nonneg hs_pos.le (by positivity)) h1mp_nn
      exact mul_le_mul h1 hs_n_corr (by norm_num) h1_nn
    have hrew : (s : ℝ) * ((3 / 4 : ℝ) * ρ * (1 - ρ)) * (19 / 20 : ℝ) =
        (57 / 80 : ℝ) * (ρ * (1 - ρ) * (s : ℝ)) := by ring
    linarith only [hprod2, hrew, hs_var_big]
  have hroot_ge100 : (100 : ℝ) ≤ Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) := by
    have h100 : (100 : ℝ) = Real.sqrt 10000 := by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h100]
    exact Real.sqrt_le_sqrt hs_var_big
  have hσ_ge_root : (8 / 10 : ℝ) * Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) ≤ σ := by
    rw [show σ = Real.sqrt v from rfl]
    have h1 : Real.sqrt ((64 / 100 : ℝ) * (ρ * (1 - ρ) * (s : ℝ))) ≤ Real.sqrt v :=
      Real.sqrt_le_sqrt (by linarith only [hv_ge, hs_var_big])
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt (64 / 100 : ℝ) = 8 / 10 by
      rw [show (64 / 100 : ℝ) = (8 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    exact h1
  have hσ80 : 80 ≤ σ := by linarith only [hroot_ge100, hσ_ge_root]
  have hρ1m_le : ρ * (1 - ρ) ≤ 1 - ρ := by nlinarith only [hρ0, hρ1]
  have hσ_le : σ ≤ (3 / 2 : ℝ) * Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) := by
    rw [show σ = Real.sqrt v from rfl]
    have hv_ub : v ≤ (9 / 4 : ℝ) * (ρ * (1 - ρ) * (s : ℝ)) := by
      rw [show v = variance id _ from rfl,
        variance_id_map_cast_hypergeometricMeasure hkA_le hs_le_n]
      have hδρ_le : δ * ρ ≤ (1 / 50 : ℝ) * (1 - ρ) := by
        have hsq : Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) ^ 2 = ρ * (1 - ρ) * (s : ℝ) :=
          Real.sq_sqrt (by positivity)
        have hsqrt_le : Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) ≤
            (1 / 100 : ℝ) * (ρ * (1 - ρ) * (s : ℝ)) := by
          nlinarith only [hroot_ge100, hsq]
        have hρ1' : ρ * (1 - ρ) * (s : ℝ) ≤ (1 - ρ) * (s : ℝ) :=
          mul_le_mul_of_nonneg_right hρ1m_le hs_pos.le
        have h2 : δ * ρ * (s : ℝ) ≤ (1 / 50 : ℝ) * (1 - ρ) * (s : ℝ) := by
          linarith only [hδρs, hsqrt_le, hρ1']
        exact le_of_mul_le_mul_right h2 hs_pos
      have h1n_le : (1 : ℝ) / (n : ℝ) ≤ (1 / 50 : ℝ) * (1 - ρ) := by
        have hsn : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le_n
        have h2 : ρ * (1 - ρ) * (s : ℝ) ≤ (1 - ρ) * (s : ℝ) :=
          mul_le_mul_of_nonneg_right hρ1m_le hs_pos.le
        have h3 : (1 - ρ) * (s : ℝ) ≤ (1 - ρ) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hsn (by linarith)
        rw [div_le_iff₀ hn_pos]; linarith only [hs_var_big, h2, h3]
      have h1mp_le : 1 - (kA : ℝ) / (n : ℝ) ≤ (6 / 5 : ℝ) * (1 - ρ) := by
        have h1 : (1 - δ) * ρ - 1 / (n : ℝ) < (kA : ℝ) / (n : ℝ) := by
          rw [lt_div_iff₀ hn_pos]
          have hfl : (1 - δ) * ρ * (n : ℝ) - 1 < (kA : ℝ) := by
            rw [hkA_eq]; exact Nat.sub_one_lt_floor _
          have hrew : ((1 - δ) * ρ - 1 / (n : ℝ)) * (n : ℝ) = (1 - δ) * ρ * (n : ℝ) - 1 := by
            field_simp [hn_pos.ne']
          linarith only [hfl, hrew]
        have hmul_sub : (1 - δ) * ρ = ρ - δ * ρ := by ring
        linarith only [h1, hmul_sub, hδρ_le, h1n_le, hρ1]
      have hp_le : (kA : ℝ) / (n : ℝ) ≤ ρ := (div_le_iff₀ hn_pos).mpr hkA_le_ρn
      have hcorr_le : ((n : ℝ) - (s : ℝ)) / ((n : ℝ) - 1) ≤ 1 := by
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        rw [div_le_one hn1_pos]
        have hρprod : ρ * (1 - ρ) ≤ 1 := by nlinarith only [hρ0, hρ1]
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by nlinarith only [hs_var_big, hρprod, hs_pos]
        linarith
      have hprod1 : (s : ℝ) * ((kA : ℝ) / (n : ℝ)) * (1 - (kA : ℝ) / (n : ℝ)) ≤
          (s : ℝ) * ρ * ((6 / 5 : ℝ) * (1 - ρ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp_le hs_pos.le) h1mp_le h1mp_nn (by positivity)
      have hstep := mul_le_mul_of_nonneg_left hcorr_le (show 0 ≤ (s : ℝ) * ((kA : ℝ) / (n : ℝ)) *
        (1 - (kA : ℝ) / (n : ℝ)) by exact mul_nonneg (mul_nonneg hs_pos.le (by positivity)) h1mp_nn)
      have hrew : (s : ℝ) * ρ * ((6 / 5 : ℝ) * (1 - ρ)) =
          (6 / 5 : ℝ) * (ρ * (1 - ρ) * (s : ℝ)) := by ring
      linarith only [hstep, hprod1, hrew, hs_var_big]
    have h2 := Real.sqrt_le_sqrt hv_ub
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt (9 / 4 : ℝ) = 3 / 2 by
      rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
    exact h2
  set kstar : ℕ := ((kA + 1) * (s + 1)) / (n + 2)
  set thresh' : ℕ := max thresh kstar
  have hkstar_le_mean : (kstar : ℝ) ≤ (s : ℝ) * (kA : ℝ) / (n : ℝ) + 2 := by
    rcases eq_or_ne kstar 0 with hk0 | hk0
    · rw [hk0, Nat.cast_zero]; positivity
    · have hk1 : (1 : ℝ) ≤ (kstar : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      have h1 : (kstar : ℝ) * ((n : ℝ) + 2) ≤ ((kA : ℝ) + 1) * ((s : ℝ) + 1) := by
        exact_mod_cast Nat.div_mul_le_self ((kA + 1) * (s + 1)) (n + 2)
      have h2 : (kstar : ℝ) * (n : ℝ) ≤ (s : ℝ) * (kA : ℝ) + (kA : ℝ) + (s : ℝ) - 1 := by
        nlinarith only [h1, hk1]
      have hkA_le_n' : (kA : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkA_le
      have hs_le_n' : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le_n
      rw [← sub_le_iff_le_add, le_div_iff₀ hn_pos]
      nlinarith only [h2, hkA_le_n', hs_le_n', hn_pos]
  have hkstar_ge_mean : (s : ℝ) * (kA : ℝ) / (n : ℝ) - 1 ≤ (kstar : ℝ) := by
    have h1_nat : (kA + 1) * (s + 1) < (kstar + 1) * (n + 2) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < n + 2)).mp (Nat.lt_succ_self kstar)
    have hkstar_le_s : kstar ≤ s := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < n + 2)]
      have hsub : n + 2 - 1 = n + 1 := by omega
      rw [hsub]
      nlinarith only [hkA_le]
    have hkstar_le_kA : kstar ≤ kA := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < n + 2)]
      have hsub : n + 2 - 1 = n + 1 := by omega
      rw [hsub]
      nlinarith only [hs_le_n]
    have hmul_nat : s * kA ≤ (kstar + 1) * n := by
      have hlt : s * kA < (kstar + 1) * n + 1 := by
        nlinarith only [h1_nat, hkstar_le_s, hkstar_le_kA]
      omega
    have hmul : (s : ℝ) * (kA : ℝ) ≤ ((kstar : ℝ) + 1) * (n : ℝ) := by exact_mod_cast hmul_nat
    have := (div_le_iff₀ hn_pos).mpr hmul
    linarith
  have hmean_ge : (1 - δ) * ρ * (s : ℝ) - 1 ≤ (s : ℝ) * (kA : ℝ) / (n : ℝ) := by
    have hfl : (1 - δ) * ρ * (n : ℝ) - 1 < (kA : ℝ) := by rw [hkA_eq]; exact Nat.sub_one_lt_floor _
    have hsn : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_le_n
    rw [le_div_iff₀ hn_pos]
    nlinarith only [hfl, hsn, hs_pos]
  have hmean_le : (s : ℝ) * (kA : ℝ) / (n : ℝ) ≤ (1 - δ) * ρ * (s : ℝ) := by
    have hfl : (kA : ℝ) ≤ (1 - δ) * ρ * (n : ℝ) := by
      rw [hkA_eq]; exact Nat.floor_le (by nlinarith only [hδ_le_eighth, hρn_pos])
    rw [div_le_iff₀ hn_pos]
    nlinarith only [hfl, hs_pos]
  have hthr_lo : kstar ≤ thresh' := le_max_right _ _
  have hthr_hi : (thresh' : ℝ) ≤ (kstar : ℝ) + 3 * σ := by
    have h1 : (thresh : ℝ) < ρ * (s : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have ht1 : (thresh : ℝ) ≤ (kstar : ℝ) + 3 * σ := by
      nlinarith only [h1, hkstar_ge_mean, hmean_ge, hδρs, hσ_ge_root, hroot_ge100]
    have ht2 : (kstar : ℝ) ≤ (kstar : ℝ) + 3 * σ := by linarith only [hσ80]
    dsimp [thresh']
    rw [Nat.cast_max]
    exact max_le ht1 ht2
  have hthr'_le : (thresh' : ℝ) ≤ ρ * (s : ℝ) + 2 := by
    have h1 : (thresh : ℝ) ≤ ρ * (s : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (kstar : ℝ) ≤ ρ * (s : ℝ) + 2 := by
      have hδρs_nn : 0 ≤ δ * ρ * (s : ℝ) := by positivity
      linarith only [hkstar_le_mean, hmean_le, hδρs_nn]
    dsimp [thresh']
    rw [Nat.cast_max]
    exact max_le (by linarith only [h1]) h2
  have hhi_le : thresh' + ⌊σ⌋₊ < min kA s := by
    rw [lt_min_iff]
    have h2 : (⌊σ⌋₊ : ℝ) ≤ σ := Nat.floor_le (by linarith only [hσ80])
    have hsq : Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) ^ 2 = ρ * (1 - ρ) * (s : ℝ) :=
      Real.sq_sqrt (by positivity)
    constructor
    · have h3 : ((thresh' + ⌊σ⌋₊ : ℕ) : ℝ) < (kA : ℝ) := by
        push_cast
        have hroot_le_ρs : Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) ≤ ρ * (s : ℝ) := by
          have hle : ρ * (1 - ρ) * (s : ℝ) ≤ ρ * (s : ℝ) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [hρ0, hρ1]) hs_pos.le
          nlinarith only [hroot_ge100, hsq, hle]
        linarith only [hthr'_le, h2, hσ_le, hroot_le_ρs, hn_ge_15ρs]
      exact_mod_cast h3
    · have h3 : ((thresh' + ⌊σ⌋₊ : ℕ) : ℝ) < (s : ℝ) := by
        push_cast
        have hle : 100 * Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) ≤ (1 - ρ) * (s : ℝ) := by
          have h1 : ρ * (1 - ρ) * (s : ℝ) ≤ (1 - ρ) * (s : ℝ) :=
            mul_le_mul_of_nonneg_right hρ1m_le hs_pos.le
          nlinarith only [hroot_ge100, hsq, h1]
        linarith only [hthr'_le, h2, hσ_le, hle, hroot_ge100]
      exact_mod_cast h3
  have htail := hypergeometric_upper_tail_lower_bound hkA_le hs_le_n hn hKm rfl
    (by norm_num : (0 : ℝ) ≤ 3) (by linarith only [hσ80]) (by linarith only [hσ80])
    hthr_lo hthr_hi hhi_le
  let _ : IsProbabilityMeasure (hypergeometricMeasure n kA s) :=
    isProbabilityMeasure_hypergeometricMeasure hkA_le hs_le_n
  have hsub_t : {k : ℕ | thresh' ≤ k} ⊆ {k : ℕ | thresh ≤ k} :=
    fun _ hk ↦ le_trans (le_max_left thresh kstar) hk
  have h25 : (3 / 20 : ℝ) * Real.exp (-25) ≤ (3 / 20 : ℝ) * Real.exp (-((3 + 2 : ℝ) ^ 2)) := by
    norm_num
  exact h25.trans (htail.trans (measureReal_mono hsub_t))

/-- Unified core engine for the repaired Appendix A lower bound on `plantedIndepHypergraph`. -/
private theorem appendix_lowerBound_core {r n s : ℕ} (hr : 1 ≤ r) {ρ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε) (hn : 20 ≤ n)
    (hδ_small : ((r + 1 : ℕ) : ℝ) * (4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) ≤ 1 / 4)
    (hq_small : ((r + 1 : ℕ) : ℝ) ≤
      (4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ) / 4)
    (hs_le_n : s ≤ n)
    (hKm : 10 * s ≤ n - ⌊(1 - 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ)⌋₊)
    (hs_var_big : 10000 ≤ ρ * (1 - ρ) * (s : ℝ))
    (hs_upper : (4 * (r.factorial : ℝ) * ε / ρ ^ r) * (s : ℝ) ≤
      2 * Real.sqrt (ρ * (1 - ρ) * (s : ℝ)))
    (hs_n_corr : (19 / 20 : ℝ) ≤ ((n : ℝ) - (s : ℝ)) / ((n : ℝ) - 1))
    (hn_ge_15ρs : 2 * ρ * (s : ℝ) + 2 + Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) <
      (⌊(1 - 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ)⌋₊ : ℝ)) :
    ∃ H : UniformHypergraph (r + 1) (Fin n),
      IsFarFromRhoIndep H ρ ε ∧
      (3 / 20 : ℝ) * Real.exp (-25) ≤
        sampleAcceptProb H s
          (fun S HS ↦ ∃ I : Finset (Fin n), I ⊆ S ∧ HS.IsStrongIndep I ∧
            ρ * (s : ℝ) ≤ (I.card : ℝ)) := by
  classical
  set δ : ℝ := 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hρn_pos : 0 < ρ * (n : ℝ) := mul_pos hρ0 hn_pos
  have hδ0 : 0 ≤ δ := by positivity
  have hq2 : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r + 1 by omega)
  have hδ_le_eighth : δ ≤ 1 / 8 := by nlinarith only [hq2, hδ0, hδ_small]
  set kA : ℕ := ⌊(1 - δ) * ρ * (n : ℝ)⌋₊
  have hkA_le_n : kA ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    apply Nat.floor_le_of_le
    have h1m : (1 - δ) * ρ ≤ ρ := by nlinarith only [hδ0, hρ0]
    nlinarith only [h1m, hρ1, hn_pos]
  obtain ⟨A, _, hA_card⟩ := Finset.exists_subset_card_eq hkA_le_n
  set H := plantedIndepHypergraph (r + 1) A
  have hfar : IsFarFromRhoIndep H ρ ε := by
    apply plantedIndepHypergraph_isFarFromRhoIndep (by omega : 2 ≤ r + 1) hρ0 hε0
      (by simp; omega) A
    · simpa [Nat.add_sub_cancel] using (hδ_small.trans (by norm_num))
    · simpa [Nat.add_sub_cancel] using hq_small
    · rw [hA_card, Fintype.card_fin]
      simpa [Nat.add_sub_cancel, δ] using Nat.floor_le (by nlinarith only [hδ_le_eighth, hρn_pos])
  refine ⟨H, hfar, ?_⟩
  set thresh : ℕ := ⌈ρ * (s : ℝ)⌉₊
  have hmono : sampleAcceptProb H s (fun S _ ↦ thresh ≤ (S ∩ A).card) ≤
      sampleAcceptProb H s
        (fun S HS ↦ ∃ I : Finset (Fin n),
          I ⊆ S ∧ HS.IsStrongIndep I ∧ ρ * (s : ℝ) ≤ (I.card : ℝ)) := by
    apply sampleAcceptProb_mono
    intro S _ hSA
    refine ⟨S ∩ A, inter_subset_left, ?_, (Nat.le_ceil _).trans (by exact_mod_cast hSA)⟩
    have hA_ind := isStrongIndep_plantedIndepHypergraph_self (q := r + 1) A
    rw [UniformHypergraph.isStrongIndep_iff] at hA_ind ⊢
    intro e he heSA
    exact hA_ind e (UniformHypergraph.mem_induce_edges_iff.mp he).1 (heSA.trans inter_subset_right)
  have hbridge : sampleAcceptProb H s (fun S _ ↦ thresh ≤ (S ∩ A).card) =
      (hypergeometricMeasure n kA s).real {k : ℕ | thresh ≤ k} := by
    rw [sampleAcceptProb_eq_card_div, ← hA_card]
    have h1 := card_filter_powersetCard_inter_ge_div (Finset.univ : Finset (Fin n)) A s thresh
    have hset : {k : ℕ | (thresh : ℝ) ≤ (k : ℝ)} = {k : ℕ | thresh ≤ k} := by
      ext k; simp
    rw [hset] at h1
    simpa [card_univ, Fintype.card_fin, univ_inter] using h1
  have hkA_le : kA ≤ n := by simpa [card_univ, Fintype.card_fin] using hkA_le_n
  have hρn_ge8 : (8 : ℝ) ≤ ρ * (n : ℝ) := by
    have : (2 : ℝ) ≤ δ * ρ * (n : ℝ) / 4 := hq2.trans hq_small
    nlinarith only [this, hδ_le_eighth, hρn_pos]
  have hδρs : δ * ρ * (s : ℝ) ≤ 2 * Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) := by
    have : δ * ρ = 4 * (r.factorial : ℝ) * ε / ρ ^ r := by
      dsimp [δ]; rw [pow_succ]; field_simp [hρ0.ne']
    rw [this]; exact hs_upper
  have htail := appendix_lowerBound_hypergeom_tail hρ0 hρ1 hn hkA_le hs_le_n hδ0 hδ_le_eighth
    hρn_ge8 rfl hKm hs_var_big hδρs hs_n_corr hn_ge_15ρs
  exact htail.trans (hbridge.symm.le.trans hmono)

/-- **Appendix A Repaired Lower Bound (exact paper sample size, `ρ ≤ 1 / 2`)**
(`main.tex:560-615`): under explicit non-asymptotic bounds matching the three `≪` hypotheses of
Appendix A together with `ρ ≤ 1 / 2`, Langberg's planted-IS hypergraph `H` on `n` vertices is
`ε`-far from the `ρ`-independent set property, and at the paper's exact sample size
`s = ⌊ρ^(2q-1) / (8 (q-1)!^2 ε^2)⌋₊`, a uniform `s`-vertex induced subhypergraph contains an
independent set of size `≥ ρ s` with explicit positive constant probability
`≥ (3 / 20) * exp (-25)`. -/
theorem appendix_lowerBound_repaired {r n : ℕ} (hr : 1 ≤ r) {ρ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ_half : ρ ≤ 1 / 2) (hε0 : 0 < ε)
    (hδ_small : ((r + 1 : ℕ) : ℝ) * (4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) ≤ 1 / 4)
    (hq_small : ((r + 1 : ℕ) : ℝ) ≤
      (4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ) / 4)
    (hs_big : 20000 ≤ ρ * (⌊ρ ^ (2 * r + 1) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2)⌋₊ : ℝ))
    (hn_big : 20 * ⌊ρ ^ (2 * r + 1) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2)⌋₊ ≤ n) :
    let s := ⌊ρ ^ (2 * r + 1) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2)⌋₊
    ∃ H : UniformHypergraph (r + 1) (Fin n),
      IsFarFromRhoIndep H ρ ε ∧
      (3 / 20 : ℝ) * Real.exp (-25) ≤
        sampleAcceptProb H s
          (fun S HS ↦ ∃ I : Finset (Fin n), I ⊆ S ∧ HS.IsStrongIndep I ∧
            ρ * (s : ℝ) ≤ (I.card : ℝ)) := by
  set s := ⌊ρ ^ (2 * r + 1) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2)⌋₊
  have hρ1 : ρ < 1 := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by nlinarith only [hρ0, hs_big]
  have hs_ge1 : 1 ≤ s := by
    have : (0 : ℕ) < s := by exact_mod_cast hs_pos
    omega
  have hn20 : 20 ≤ n := by omega
  have hvar_big : 10000 ≤ ρ * (1 - ρ) * (s : ℝ) := by nlinarith only [hρ0, hρ_half, hs_big]
  have hs_le_real : (s : ℝ) ≤ ρ ^ (2 * r + 1) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2) :=
    Nat.floor_le (by positivity)
  have hs_upper : (4 * (r.factorial : ℝ) * ε / ρ ^ r) * (s : ℝ) ≤
      2 * Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) := by
    have hsq_le : ((4 * (r.factorial : ℝ) * ε / ρ ^ r) * (s : ℝ)) ^ 2 ≤
        4 * (ρ * (1 - ρ) * (s : ℝ)) := by
      have h1 : ((4 * (r.factorial : ℝ) * ε / ρ ^ r) * (s : ℝ)) ^ 2 =
          (16 * (r.factorial : ℝ) ^ 2 * ε ^ 2 / ρ ^ (2 * r)) * (s : ℝ) * (s : ℝ) := by
        rw [mul_pow, div_pow, mul_pow, mul_pow, ← pow_mul, mul_comm r 2]; ring
      have h2 : (16 * (r.factorial : ℝ) ^ 2 * ε ^ 2 / ρ ^ (2 * r)) *
            (ρ ^ (2 * r + 1) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2)) = 2 * ρ := by
        rw [pow_succ]
        have hρ2r : ρ ^ (2 * r) ≠ 0 := (pow_pos hρ0 (2 * r)).ne'
        have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hρ2r, hfac, hε0.ne']; ring
      have h3 : (16 * (r.factorial : ℝ) ^ 2 * ε ^ 2 / ρ ^ (2 * r)) * (s : ℝ) ≤ 2 * ρ := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_left hs_le_real (by positivity)
      rw [h1]
      have h4 := mul_le_mul_of_nonneg_right h3 hs_pos.le
      have h5 : ρ ≤ 2 * ρ * (1 - ρ) := by nlinarith only [hρ0, hρ_half]
      have h6 : 2 * ρ * (s : ℝ) ≤ 4 * (ρ * (1 - ρ) * (s : ℝ)) := by
        have := mul_le_mul_of_nonneg_right h5 hs_pos.le
        linarith
      linarith
    have h2 : Real.sqrt (((4 * (r.factorial : ℝ) * ε / ρ ^ r) * (s : ℝ)) ^ 2) ≤
        Real.sqrt (4 * (ρ * (1 - ρ) * (s : ℝ))) := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
    exact h2
  have hKm : 10 * s ≤ n - ⌊(1 - 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ)⌋₊ := by
    set kA := ⌊(1 - 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ)⌋₊
    have hkA_le : (kA : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      have hq2 : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r + 1 by omega)
      have hδ0 : 0 ≤ 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1) := by positivity
      have hδ_le : 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1) ≤ 1 / 8 := by
        nlinarith only [hq2, hδ_small, hδ0]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hρn_pos : 0 < ρ * (n : ℝ) := mul_pos hρ0 hn_pos
      have h1 : (kA : ℝ) ≤ (1 - 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ) :=
        Nat.floor_le (by nlinarith only [hδ_le, hρn_pos])
      have h2 : (kA : ℝ) ≤ ρ * (n : ℝ) := by nlinarith only [h1, hδ0, hρn_pos]
      nlinarith only [h2, hρ_half, hn_pos]
    have h10s : (10 * s : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      have h20 : (20 * s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
      linarith
    have hsum : ((10 * s + kA : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    have hnat : 10 * s + kA ≤ n := by exact_mod_cast hsum
    omega
  have hcorr : (19 / 20 : ℝ) ≤ ((n : ℝ) - (s : ℝ)) / ((n : ℝ) - 1) := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
      linarith
    rw [le_div_iff₀ hn1]
    have h20s : 20 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    nlinarith only [h20s, hn1]
  have hn15 : 2 * ρ * (s : ℝ) + 2 + Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) <
      (⌊(1 - 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ)⌋₊ : ℝ) := by
    have hfl : (1 - 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ) - 1 <
        (⌊(1 - 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ)⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    have hq2 : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r + 1 by omega)
    have hδ_le : 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1) ≤ 1 / 8 := by
      nlinarith only [hq2, hδ_small, show 0 ≤ 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1) by positivity]
    have h20s : 20 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    have hroot_le : Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) ≤ ρ * (s : ℝ) := by
      have h1 : ρ * (1 - ρ) * (s : ℝ) ≤ (ρ * (s : ℝ)) ^ 2 := by nlinarith only [hρ0, hρ1, hs_big]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hρn_ge : 20 * (ρ * (s : ℝ)) ≤ ρ * (n : ℝ) := by nlinarith only [hρ0, h20s]
    nlinarith only [hfl, hδ_le, hρn_ge, hroot_le, hs_big]
  exact appendix_lowerBound_core hr hρ0 hρ1 hε0 hn20 hδ_small hq_small (by omega)
    hKm hvar_big hs_upper hcorr hn15

/-- **Appendix A Repaired Lower Bound (general `ρ ∈ (0, 1)` with exact `1 - ρ` scaling)**:
valid for ALL `ρ ∈ (0, 1)` (including `ρ → 1`) at sample size
`s = ⌊ρ^(2q-1) (1 - ρ) / (8 (q-1)!^2 ε^2)⌋₊`. -/
theorem appendix_lowerBound_repaired_general {r n : ℕ} (hr : 1 ≤ r) {ρ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε0 : 0 < ε)
    (hδ_small : ((r + 1 : ℕ) : ℝ) * (4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) ≤ 1 / 4)
    (hq_small : ((r + 1 : ℕ) : ℝ) ≤
      (4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ) / 4)
    (hs_big : 10000 ≤ ρ * (1 - ρ) *
      (⌊ρ ^ (2 * r + 1) * (1 - ρ) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2)⌋₊ : ℝ))
    (hn_big : 20 * (⌊ρ ^ (2 * r + 1) * (1 - ρ) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2)⌋₊ : ℝ) ≤
      (1 - ρ) * (n : ℝ)) :
    let s := ⌊ρ ^ (2 * r + 1) * (1 - ρ) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2)⌋₊
    ∃ H : UniformHypergraph (r + 1) (Fin n),
      IsFarFromRhoIndep H ρ ε ∧
      (3 / 20 : ℝ) * Real.exp (-25) ≤
        sampleAcceptProb H s
          (fun S HS ↦ ∃ I : Finset (Fin n), I ⊆ S ∧ HS.IsStrongIndep I ∧
            ρ * (s : ℝ) ≤ (I.card : ℝ)) := by
  set s := ⌊ρ ^ (2 * r + 1) * (1 - ρ) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2)⌋₊
  have hρ1ρ : 0 < ρ * (1 - ρ) := mul_pos hρ0 (by linarith)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by nlinarith only [hρ1ρ, hs_big]
  have hs_ge1 : 1 ≤ s := by
    have : (0 : ℕ) < s := by exact_mod_cast hs_pos
    omega
  have h20s_le_n : 20 * (s : ℝ) ≤ (n : ℝ) := by nlinarith only [hρ0, hρ1, hs_pos, hn_big]
  have h20s_nat : 20 * s ≤ n := by exact_mod_cast h20s_le_n
  have hn20 : 20 ≤ n := by omega
  have hs_le_real : (s : ℝ) ≤ ρ ^ (2 * r + 1) * (1 - ρ) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2) :=
    Nat.floor_le (by positivity)
  have hs_upper : (4 * (r.factorial : ℝ) * ε / ρ ^ r) * (s : ℝ) ≤
      2 * Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) := by
    have hsq_le : ((4 * (r.factorial : ℝ) * ε / ρ ^ r) * (s : ℝ)) ^ 2 ≤
        4 * (ρ * (1 - ρ) * (s : ℝ)) := by
      have h1 : ((4 * (r.factorial : ℝ) * ε / ρ ^ r) * (s : ℝ)) ^ 2 =
          (16 * (r.factorial : ℝ) ^ 2 * ε ^ 2 / ρ ^ (2 * r)) * (s : ℝ) * (s : ℝ) := by
        rw [mul_pow, div_pow, mul_pow, mul_pow, ← pow_mul, mul_comm r 2]; ring
      have h2 : (16 * (r.factorial : ℝ) ^ 2 * ε ^ 2 / ρ ^ (2 * r)) *
            (ρ ^ (2 * r + 1) * (1 - ρ) / (8 * (r.factorial : ℝ) ^ 2 * ε ^ 2)) =
          2 * ρ * (1 - ρ) := by
        rw [pow_succ]
        have hρ2r : ρ ^ (2 * r) ≠ 0 := (pow_pos hρ0 (2 * r)).ne'
        have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hρ2r, hfac, hε0.ne']; ring
      have h3 : (16 * (r.factorial : ℝ) ^ 2 * ε ^ 2 / ρ ^ (2 * r)) * (s : ℝ) ≤ 2 * ρ * (1 - ρ) := by
        rw [← h2]
        exact mul_le_mul_of_nonneg_left hs_le_real (by positivity)
      rw [h1]
      have h4 := mul_le_mul_of_nonneg_right h3 hs_pos.le
      have h5 : 0 ≤ ρ * (1 - ρ) * (s : ℝ) := mul_nonneg hρ1ρ.le hs_pos.le
      linarith
    have h2 : Real.sqrt (((4 * (r.factorial : ℝ) * ε / ρ ^ r) * (s : ℝ)) ^ 2) ≤
        Real.sqrt (4 * (ρ * (1 - ρ) * (s : ℝ))) := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
    exact h2
  have hKm : 10 * s ≤ n - ⌊(1 - 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ)⌋₊ := by
    set kA := ⌊(1 - 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ)⌋₊
    have hkA_le : (kA : ℝ) ≤ ρ * (n : ℝ) := by
      have hq2 : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r + 1 by omega)
      have hδ0 : 0 ≤ 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1) := by positivity
      have hδ_le : 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1) ≤ 1 / 8 := by
        nlinarith only [hq2, hδ_small, hδ0]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hρn_pos : 0 < ρ * (n : ℝ) := mul_pos hρ0 hn_pos
      have h1 : (kA : ℝ) ≤ (1 - 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ) :=
        Nat.floor_le (by nlinarith only [hδ_le, hρn_pos])
      nlinarith only [h1, hδ0, hρn_pos]
    have hsum_le : ((10 * s + kA : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      linarith
    have hnat : 10 * s + kA ≤ n := by exact_mod_cast hsum_le
    omega
  have hcorr : (19 / 20 : ℝ) ≤ ((n : ℝ) - (s : ℝ)) / ((n : ℝ) - 1) := by
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
      linarith
    rw [le_div_iff₀ hn1]
    nlinarith only [h20s_le_n, hn1]
  have hn15 : 2 * ρ * (s : ℝ) + 2 + Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) <
      (⌊(1 - 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ)⌋₊ : ℝ) := by
    have hfl : (1 - 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ) - 1 <
        (⌊(1 - 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1)) * ρ * (n : ℝ)⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    have hq2 : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r + 1 by omega)
    have hδ_le : 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1) ≤ 1 / 8 := by
      nlinarith only [hq2, hδ_small, show 0 ≤ 4 * (r.factorial : ℝ) * ε / ρ ^ (r + 1) by positivity]
    have hroot_le : Real.sqrt (ρ * (1 - ρ) * (s : ℝ)) ≤ ρ * (s : ℝ) := by
      have h1 : ρ * (1 - ρ) * (s : ℝ) ≤ (ρ * (s : ℝ)) ^ 2 := by
        have hρs : 10000 ≤ ρ * (s : ℝ) := by nlinarith only [hρ0, hρ1, hs_pos, hs_big]
        nlinarith only [hρ0, hρ1, hs_pos, hρs]
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hρn_ge : 20 * (ρ * (s : ℝ)) ≤ ρ * (n : ℝ) := by nlinarith only [hρ0, h20s_le_n]
    have hρs_ge : 10000 ≤ ρ * (s : ℝ) := by nlinarith only [hρ0, hρ1, hs_pos, hs_big]
    nlinarith only [hfl, hδ_le, hρn_ge, hroot_le, hρs_ge]
  exact appendix_lowerBound_core hr hρ0 hρ1 hε0 hn20 hδ_small hq_small (by omega)
    hKm hs_big hs_upper hcorr hn15

/-! ### Part 5: Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Non-degenerate witness on `Fin 6` for `q = 2` (`K_6` minus `{0, 1}`): has a `(1 / 3)`-IS
(`{0, 1}`), is `(1 / 36)`-far from having a `(1 / 2)`-IS, and produces a nontrivial container. -/
theorem nonvacuity_witness_graph_fin6 :
    let H := plantedIndepHypergraph 2 ({(0 : Fin 6), 1} : Finset (Fin 6))
    HasRhoIndepSet H (1 / 3) ∧
    IsFarFromRhoIndep H (1 / 2) (1 / 36) ∧
    ¬ HasRhoIndepSet H (1 / 2) := by
  set A : Finset (Fin 6) := {0, 1}
  set H := plantedIndepHypergraph 2 A
  have hAcard : A.card = 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [hasRhoIndepSet_iff]
    refine ⟨A, isStrongIndep_plantedIndepHypergraph_self A, ?_⟩
    rw [Fintype.card_fin, hAcard]
    norm_num
  · rw [isFarFromRhoIndep_iff_forall_induce]
    intro S hS
    rw [Fintype.card_fin] at hS ⊢
    have hS3 : 3 ≤ S.card := by
      have : (3 : ℝ) ≤ (S.card : ℝ) := by linarith
      exact_mod_cast this
    rw [card_edges_induce_plantedIndepHypergraph]
    have hSA : (S ∩ A).card ≤ 2 := (card_le_card inter_subset_right).trans hAcard.le
    have hch1 : 3 ≤ S.card.choose 2 := by
      calc
        3 = (3 : ℕ).choose 2 := by decide
        _ ≤ S.card.choose 2 := Nat.choose_le_choose 2 hS3
    have hch2 : (S ∩ A).card.choose 2 ≤ 1 := by
      calc
        (S ∩ A).card.choose 2 ≤ (2 : ℕ).choose 2 := Nat.choose_le_choose 2 hSA
        _ = 1 := by decide
    have h2 : 2 ≤ S.card.choose 2 - (S ∩ A).card.choose 2 := by omega
    have hr : (2 : ℝ) ≤ ((S.card.choose 2 - (S ∩ A).card.choose 2 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  · intro hhas
    obtain ⟨I, hI, hIcard⟩ := hasRhoIndepSet_iff.mp hhas
    rw [Fintype.card_fin] at hIcard
    have hI3 : 3 ≤ I.card := by
      have : (3 : ℝ) ≤ (I.card : ℝ) := by linarith
      exact_mod_cast this
    rcases (isStrongIndep_plantedIndepHypergraph_iff (by omega : 1 ≤ 2)).mp hI with hlt | hsub
    · omega
    · have : I.card ≤ 2 := (card_le_card hsub).trans hAcard.le
      omega

/-- Non-degenerate witness on `Fin 6` for `q = 3` (`K_6^(3)` minus `{0, 1, 2}`): has a
`(1 / 2)`-IS, is `(1 / 216)`-far from having a `(2 / 3)`-IS, and instantiates Theorem 1
(`sampleComplexity_upperBound`) on a genuinely 3-uniform hypergraph. -/
theorem nonvacuity_witness_hypergraph3_fin6 :
    let H := plantedIndepHypergraph 3 ({(0 : Fin 6), 1, 2} : Finset (Fin 6))
    HasRhoIndepSet H (1 / 2) ∧
    IsFarFromRhoIndep H (2 / 3) (1 / 216) ∧
    IsRhoIndepTester 3 (Fin 6) (2 / 3) (1 / 216) (1 / 16) (1 / 32)
      (testerSampleSize 2 (2 / 3) (1 / 216) 6) (naturalIndepAccept (2 / 3)) := by
  set A : Finset (Fin 6) := {0, 1, 2}
  set H := plantedIndepHypergraph 3 A
  have hAcard : A.card = 3 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [hasRhoIndepSet_iff]
    refine ⟨A, isStrongIndep_plantedIndepHypergraph_self A, ?_⟩
    rw [Fintype.card_fin, hAcard]
    norm_num
  · rw [isFarFromRhoIndep_iff_forall_induce]
    intro S hS
    rw [Fintype.card_fin] at hS ⊢
    have hS4 : 4 ≤ S.card := by
      have : (4 : ℝ) ≤ (S.card : ℝ) := by linarith
      exact_mod_cast this
    rw [card_edges_induce_plantedIndepHypergraph]
    have hSA : (S ∩ A).card ≤ 3 := (card_le_card inter_subset_right).trans hAcard.le
    have hch1 : 4 ≤ S.card.choose 3 := by
      calc
        4 = (4 : ℕ).choose 3 := by decide
        _ ≤ S.card.choose 3 := Nat.choose_le_choose 3 hS4
    have hch2 : (S ∩ A).card.choose 3 ≤ 1 := by
      calc
        (S ∩ A).card.choose 3 ≤ (3 : ℕ).choose 3 := Nat.choose_le_choose 3 hSA
        _ = 1 := by decide
    have h3 : 3 ≤ S.card.choose 3 - (S ∩ A).card.choose 3 := by omega
    have hr : (3 : ℝ) ≤ ((S.card.choose 3 - (S ∩ A).card.choose 3 : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  · exact (sampleComplexity_upperBound (V := Fin 6) (by omega : 1 ≤ 2)
      (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 216) (by simp)).1

end Papers.arxiv_2607_13011
