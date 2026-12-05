module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, "Almost Every Graph Is
   Reconstructible from Its Token Graphs", arXiv:2608.22094, https://arxiv.org/abs/2608.22094.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_22094.BinomialCommonNeighbors
public import Papers.arxiv_2608_22094.Reconstruction

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Sym.Card


/-!
# Probabilistic Tail Bounds and Almost-Everywhere Token-Graph Reconstruction

This module formalizes the probabilistic analysis and main theorem of Yuanming Luo's
*"Almost Every Graph Is Reconstructible from Its Token Graphs"* (`arXiv:2608.22094`):

1. **Common-neighbor events and mutual independence**:
   - `Papers.arxiv_2608_22094.erdosRenyiMeasure_half_real_mem_commonNeighbors` and
     `Papers.arxiv_2608_22094.binomialRandom_half_real_mem_commonNeighbors`: each vertex
     `w ∉ {u, v}` is a common neighbor of `u ≠ v` in `G(V, 1/2)` with probability `1 / 4`.
   - `Papers.arxiv_2608_22094.iIndepSet_mem_commonNeighbors_erdosRenyi` and
     `Papers.arxiv_2608_22094.iIndepSet_mem_commonNeighbors_binomialRandom`: these events are
     mutually independent across all `w ∉ {u, v}`.
2. **`O(n^4 (3/4)^n)` pair-tail bound and `O(n^6 (3/4)^n)` union bound**:
   - `Papers.arxiv_2608_22094.erdosRenyiMeasure_half_real_commonNeighborCount_le_four_le` and
     `Papers.arxiv_2608_22094.isBigO_commonNeighborCount_le_four_tail`:
     `(3/4)^(n - 2) * ∑ j ∈ range 5, (n - 2).choose j * 3⁻¹ ^ j = O(n^4 * (3/4)^n)`.
   - `Papers.arxiv_2608_22094.admissibleAugment_ne_top_iff`,
     `Papers.arxiv_2608_22094.erdosRenyiMeasure_half_real_admissibleAugment_ne_top_le`,
     `Papers.arxiv_2608_22094.isBigO_erdosRenyiMeasure_admissibleAugment_ne_top`, and
     `Papers.arxiv_2608_22094.tendsto_erdosRenyiMeasure_admissibleAugment_ne_top`:
     union bound over `n.choose 2` pairs giving `P(C(G_n) ≠ K_n) = O(n^6 * (3/4)^n) → 0`.
3. **Almost every graph is reconstructible from its token graphs**:
   - `Papers.arxiv_2608_22094.tendsto_erdosRenyiMeasure_admissibleAugment_eq_top`,
     `Papers.arxiv_2608_22094.tendsto_binomialRandom_admissibleAugment_eq_top`, and
     `Papers.arxiv_2608_22094.almostAll_admissibleAugment_eq_top`: `P(C(G_n) = K_n) → 1`.
   - `Papers.arxiv_2608_22094.almostAll_tokenGraphReconstructible`,
     `Papers.arxiv_2608_22094.tendsto_erdosRenyiMeasure_tokenGraphReconstructible`, and
     `Papers.arxiv_2608_22094.tendsto_binomialRandom_tokenGraphReconstructible`: almost every
     labeled finite graph satisfies `TokenGraphReconstructible`.

## Main declarations

- `Papers.arxiv_2608_22094.erdosRenyiMeasure_half_real_mem_commonNeighbors`
- `Papers.arxiv_2608_22094.binomialRandom_half_real_mem_commonNeighbors`
- `Papers.arxiv_2608_22094.iIndepSet_mem_commonNeighbors_erdosRenyi`
- `Papers.arxiv_2608_22094.iIndepSet_mem_commonNeighbors_binomialRandom`
- `Papers.arxiv_2608_22094.erdosRenyiMeasure_half_real_commonNeighborCount_le_four_le`
- `Papers.arxiv_2608_22094.isBigO_commonNeighborCount_le_four_tail`
- `Papers.arxiv_2608_22094.admissibleAugment_ne_top_iff`
- `Papers.arxiv_2608_22094.erdosRenyiMeasure_half_real_admissibleAugment_ne_top_le`
- `Papers.arxiv_2608_22094.isBigO_erdosRenyiMeasure_admissibleAugment_ne_top`
- `Papers.arxiv_2608_22094.isBigO_binomialRandom_admissibleAugment_ne_top`
- `Papers.arxiv_2608_22094.tendsto_erdosRenyiMeasure_admissibleAugment_ne_top`
- `Papers.arxiv_2608_22094.tendsto_binomialRandom_admissibleAugment_ne_top`
- `Papers.arxiv_2608_22094.tendsto_erdosRenyiMeasure_admissibleAugment_eq_top`
- `Papers.arxiv_2608_22094.tendsto_binomialRandom_admissibleAugment_eq_top`
- `Papers.arxiv_2608_22094.almostAll_admissibleAugment_eq_top`
- `Papers.arxiv_2608_22094.almostAll_tokenGraphReconstructible`
- `Papers.arxiv_2608_22094.tendsto_erdosRenyiMeasure_tokenGraphReconstructible`
- `Papers.arxiv_2608_22094.tendsto_binomialRandom_tokenGraphReconstructible`

## Source correspondence

Corresponds to `proofread_token_graphs.tex` (`arXiv:2608.22094`):
- Lines 67–72: `erdosRenyiMeasure_half_real_mem_commonNeighbors`,
  `iIndepSet_mem_commonNeighbors_erdosRenyi`,
  `erdosRenyiMeasure_half_real_commonNeighborCount_le_four_le`,
  `isBigO_commonNeighborCount_le_four_tail`.
- Lines 73–76: `admissibleAugment_ne_top_iff`,
  `erdosRenyiMeasure_half_real_admissibleAugment_ne_top_le`,
  `isBigO_erdosRenyiMeasure_admissibleAugment_ne_top`,
  `tendsto_erdosRenyiMeasure_admissibleAugment_ne_top`.
- Lines 23, 33, 77: `tendsto_erdosRenyiMeasure_admissibleAugment_eq_top`,
  `almostAll_admissibleAugment_eq_top`, `almostAll_tokenGraphReconstructible`,
  `tendsto_erdosRenyiMeasure_tokenGraphReconstructible`,
  `tendsto_binomialRandom_tokenGraphReconstructible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22094

open Asymptotics Filter Finset MeasureTheory Measure ProbabilityTheory SimpleGraph
open scoped ProbabilityTheory Topology unitInterval

/-! ### 1. Probability `1/4` and Mutual Independence of Common-Neighbor Indicators -/

section CommonNeighborIndependence

private lemma measurableSet_graph {V : Type*} [Finite V] (S : Set (SimpleGraph V)) :
    MeasurableSet S := by
  change @MeasurableSet (SimpleGraph V) inferInstance S
  rw [measurableSpace_simpleGraph_eq_top]
  trivial

private def witnessEdgeEmb {V : Type*} {u v : V} (huv : u ≠ v) :
    {w : V // w ≠ u ∧ w ≠ v} × Bool ↪ {e : Sym2 V // ¬ e.IsDiag} where
  toFun p :=
    if p.2 then
      ⟨s(v, p.1.1), Sym2.mk_isDiag_iff.not.mpr p.1.2.2.symm⟩
    else
      ⟨s(u, p.1.1), Sym2.mk_isDiag_iff.not.mpr p.1.2.1.symm⟩
  inj' := by
    rintro ⟨⟨w₁, hw1u, hw1v⟩, b₁⟩ ⟨⟨w₂, hw2u, hw2v⟩, b₂⟩ h
    have h1 := congrArg Subtype.val h
    cases b₁ <;> cases b₂ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Sym2.eq_iff] at h1
    · rcases h1 with ⟨_, rfl⟩ | ⟨h1a, _⟩
      · rfl
      · exact (hw2u h1a.symm).elim
    · rcases h1 with ⟨huv', _⟩ | ⟨h1a, _⟩
      · exact (huv huv').elim
      · exact (hw2u h1a.symm).elim
    · rcases h1 with ⟨hvu', _⟩ | ⟨h1a, _⟩
      · exact (huv hvu'.symm).elim
      · exact (hw2v h1a.symm).elim
    · rcases h1 with ⟨_, rfl⟩ | ⟨h1a, _⟩
      · rfl
      · exact (hw2v h1a.symm).elim

private lemma witnessEdgeEmb_false {V : Type*} {u v : V} (huv : u ≠ v)
    (w : {w : V // w ≠ u ∧ w ≠ v}) :
    witnessEdgeEmb huv (w, false) =
      ⟨s(u, w.1), Sym2.mk_isDiag_iff.not.mpr w.2.1.symm⟩ := rfl

private lemma witnessEdgeEmb_true {V : Type*} {u v : V} (huv : u ≠ v)
    (w : {w : V // w ≠ u ∧ w ≠ v}) :
    witnessEdgeEmb huv (w, true) =
      ⟨s(v, w.1), Sym2.mk_isDiag_iff.not.mpr w.2.2.symm⟩ := rfl

private lemma bernoulliHomMeasure_real_forall_true {ι : Type*}
    (p : unitInterval) (E : Finset ι) :
    (bernoulliHomMeasure ι p).real {ω : ι → Bool | ∀ e ∈ E, ω e = true} = (p : ℝ) ^ E.card := by
  let S : Set ι := (E : Set ι)
  have hm_dom : Measurable (S.domRestrict : (ι → Bool) → (S → Bool)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply e.1
  have hm_sing : MeasurableSet ({fun _ : S ↦ true} : Set (S → Bool)) := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hpre : {ω : ι → Bool | ∀ e ∈ E, ω e = true} =
      S.domRestrict ⁻¹' ({fun _ : S ↦ true} : Set (S → Bool)) := by
    ext ω; simp [S, Set.domRestrict, funext_iff]
  rw [hpre, bernoulliHomMeasure_def, measureReal_def, ← Measure.map_apply hm_dom hm_sing,
    map_domRestrict_bernoulliProdMeasure, ← measureReal_def, bernoulliProdMeasure_real_singleton]
  simp [S, Finset.prod_const]

private lemma erdosRenyiMeasure_half_real_biInter_mem_commonNeighbors
    {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v)
    (s : Finset {w : V // w ≠ u ∧ w ≠ v}) :
    (erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩).real
        (⋂ w ∈ s, {G : SimpleGraph V | w.1 ∈ G.commonNeighbors u v}) =
      (1 / 4 : ℝ) ^ s.card := by
  classical
  let ι := {e : Sym2 V // ¬ e.IsDiag}
  let E : Finset ι := (s ×ˢ (Finset.univ : Finset Bool)).map (witnessEdgeEmb huv)
  have hE_card : E.card = 2 * s.card := by
    rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  have hpre : edgeBoolEquiv V ⁻¹'
        (⋂ w ∈ s, {G : SimpleGraph V | w.1 ∈ G.commonNeighbors u v}) =
      {ω : ι → Bool | ∀ e ∈ E, ω e = true} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, mem_commonNeighbors,
      edgeBoolEquiv_adj, Finset.mem_map, Finset.mem_product, Finset.mem_univ, and_true, E]
    constructor
    · rintro h _ ⟨⟨w, b⟩, hw, rfl⟩
      have hw' := h w hw
      cases b
      · rw [witnessEdgeEmb_false]; exact hw'.1.2
      · rw [witnessEdgeEmb_true]; exact hw'.2.2
    · intro h w hw
      have hf : ω (witnessEdgeEmb huv (w, false)) = true := h _ ⟨(w, false), hw, rfl⟩
      have ht : ω (witnessEdgeEmb huv (w, true)) = true := h _ ⟨(w, true), hw, rfl⟩
      rw [witnessEdgeEmb_false] at hf
      rw [witnessEdgeEmb_true] at ht
      exact ⟨⟨w.2.1.symm, hf⟩, ⟨w.2.2.symm, ht⟩⟩
  rw [erdosRenyiMeasure_real_apply, hpre, bernoulliHomMeasure_real_forall_true, hE_card, pow_mul]
  norm_num

/-- In `erdosRenyiMeasure V ⟨1 / 2, _⟩`, each vertex `w` distinct from `u` and `v` (`u ≠ v`) is a
common neighbor of `u` and `v` with probability `1 / 4`. -/
theorem erdosRenyiMeasure_half_real_mem_commonNeighbors
    {V : Type*} [Fintype V] {u v w : V} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) :
    (erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph V | w ∈ G.commonNeighbors u v} = 1 / 4 := by
  let w₀ : {x : V // x ≠ u ∧ x ≠ v} := ⟨w, hwu, hwv⟩
  have h := erdosRenyiMeasure_half_real_biInter_mem_commonNeighbors huv {w₀}
  simpa [w₀] using h

/-- In `G(V, 1/2)`, each vertex `w` distinct from `u` and `v` (`u ≠ v`) is a common neighbor of
`u` and `v` with probability `1 / 4`. -/
theorem binomialRandom_half_real_mem_commonNeighbors
    {V : Type*} [Finite V] {u v w : V} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) :
    (G(V, ⟨1 / 2, by norm_num⟩)).real
        {G : SimpleGraph V | w ∈ G.commonNeighbors u v} = 1 / 4 := by
  cases nonempty_fintype V
  rw [← erdosRenyiMeasure_eq_binomialRandom]
  exact erdosRenyiMeasure_half_real_mem_commonNeighbors huv hwu hwv

/-- For fixed distinct vertices `u ≠ v` in a finite vertex type `V`, the events
`{G | w.1 ∈ G.commonNeighbors u v}` are mutually independent across `w : {w : V // w ≠ u ∧ w ≠ v}`
under `erdosRenyiMeasure V ⟨1 / 2, _⟩`. -/
theorem iIndepSet_mem_commonNeighbors_erdosRenyi
    {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) :
    iIndepSet (fun w : {w : V // w ≠ u ∧ w ≠ v} ↦ {G : SimpleGraph V | w.1 ∈ G.commonNeighbors u v})
      (erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩) := by
  classical
  let μ := erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩
  let f : {w : V // w ≠ u ∧ w ≠ v} → Set (SimpleGraph V) :=
    fun w ↦ {G : SimpleGraph V | w.1 ∈ G.commonNeighbors u v}
  rw [iIndepSet_iff_meas_biInter (fun _ ↦ measurableSet_graph _)]
  intro s
  have hreal_lhs : μ.real (⋂ i ∈ s, f i) = (1 / 4 : ℝ) ^ s.card :=
    erdosRenyiMeasure_half_real_biInter_mem_commonNeighbors huv s
  have hreal_single : ∀ i : {w : V // w ≠ u ∧ w ≠ v}, μ.real (f i) = 1 / 4 := fun i ↦
    erdosRenyiMeasure_half_real_mem_commonNeighbors huv i.2.1 i.2.2
  have hfin_lhs : μ (⋂ i ∈ s, f i) ≠ ⊤ := measure_ne_top μ _
  rw [← ENNReal.ofReal_toReal hfin_lhs, ← measureReal_def, hreal_lhs]
  have hsingle : ∀ i ∈ s, μ (f i) = ENNReal.ofReal (1 / 4 : ℝ) := fun i _ ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (f i)), ← measureReal_def, hreal_single i]
  rw [Finset.prod_congr rfl hsingle, Finset.prod_const,
    ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / 4)]

/-- For fixed distinct vertices `u ≠ v` in a finite vertex type `V`, the events
`{G | w.1 ∈ G.commonNeighbors u v}` are mutually independent across `w : {w : V // w ≠ u ∧ w ≠ v}`
under `G(V, 1/2)`. -/
theorem iIndepSet_mem_commonNeighbors_binomialRandom
    {V : Type*} [Finite V] {u v : V} (huv : u ≠ v) :
    iIndepSet (fun w : {w : V // w ≠ u ∧ w ≠ v} ↦ {G : SimpleGraph V | w.1 ∈ G.commonNeighbors u v})
      G(V, ⟨1 / 2, by norm_num⟩) := by
  cases nonempty_fintype V
  rw [← erdosRenyiMeasure_eq_binomialRandom]
  exact iIndepSet_mem_commonNeighbors_erdosRenyi huv

end CommonNeighborIndependence

/-! ### 2. `O(n^4 (3/4)^n)` Pair-Tail Bound and `O(n^6 (3/4)^n)` Union Bound -/

section TailAndUnionBounds

private lemma succ_mul_choose_succ_eq (m j : ℕ) :
    (j + 1) * (m + 1).choose (j + 1) = (m + 1) * m.choose j := by
  induction m generalizing j with
  | zero =>
    rcases j with _ | j
    · simp
    · simpa using Nat.choose_eq_zero_of_lt (by omega : 1 < j + 2)
  | succ m ih =>
    rcases j with _ | j
    · simp
    · calc (j + 1 + 1) * (m + 1 + 1).choose (j + 1 + 1)
          = (j + 1) * (m + 1).choose (j + 1) + (m + 1).choose (j + 1) +
              (j + 1 + 1) * (m + 1).choose (j + 1 + 1) := by
            rw [Nat.choose_succ_succ (m + 1) (j + 1)]; ring
        _ = (m + 1) * m.choose j + (m.choose j + m.choose (j + 1)) +
              (m + 1) * m.choose (j + 1) := by
            rw [ih j, ih (j + 1), Nat.choose_succ_succ m j]
        _ = (m + 1 + 1) * (m + 1).choose (j + 1) := by
            rw [Nat.choose_succ_succ m j]; ring

private lemma choose_le_pow (m j : ℕ) : m.choose j ≤ m ^ j := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rcases m with _ | m
    · simp
    · have h1 : (m + 1).choose (j + 1) ≤ (j + 1) * (m + 1).choose (j + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
      rw [succ_mul_choose_succ_eq] at h1
      calc (m + 1).choose (j + 1)
          ≤ (m + 1) * m.choose j := h1
        _ ≤ (m + 1) * m ^ j := Nat.mul_le_mul_left (m + 1) (ih m)
        _ ≤ (m + 1) * (m + 1) ^ j :=
            Nat.mul_le_mul_left (m + 1) (Nat.pow_le_pow_left (Nat.le_succ m) j)
        _ = (m + 1) ^ (j + 1) := by rw [pow_succ']

private lemma pair_tail_le_const_mul {n : ℕ} (hn : 2 ≤ n) :
    (3 / 4 : ℝ) ^ (n - 2) *
        ∑ j ∈ Finset.range 5, ((n - 2).choose j : ℝ) * (3 : ℝ)⁻¹ ^ j ≤
      (80 / 9 : ℝ) * (n : ℝ) ^ 4 * (3 / 4 : ℝ) ^ n := by
  have hn1 : 1 ≤ n := by omega
  have hterm : ∀ j ∈ Finset.range 5,
      ((n - 2).choose j : ℝ) * (3 : ℝ)⁻¹ ^ j ≤ (n : ℝ) ^ 4 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hcho : (n - 2).choose j ≤ n ^ 4 := calc
      (n - 2).choose j ≤ (n - 2) ^ j := choose_le_pow (n - 2) j
      _ ≤ n ^ j := Nat.pow_le_pow_left (Nat.sub_le n 2) j
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by omega)
    have hchoR : ((n - 2).choose j : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast hcho
    have hinv_le : ((3 : ℝ)⁻¹) ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    calc ((n - 2).choose j : ℝ) * (3 : ℝ)⁻¹ ^ j
        ≤ ((n - 2).choose j : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg _)
      _ = ((n - 2).choose j : ℝ) := mul_one _
      _ ≤ (n : ℝ) ^ 4 := hchoR
  have hsum : ∑ j ∈ Finset.range 5, ((n - 2).choose j : ℝ) * (3 : ℝ)⁻¹ ^ j ≤
      5 * (n : ℝ) ^ 4 := by
    calc ∑ j ∈ Finset.range 5, ((n - 2).choose j : ℝ) * (3 : ℝ)⁻¹ ^ j
        ≤ ∑ _ ∈ Finset.range 5, (n : ℝ) ^ 4 := Finset.sum_le_sum hterm
      _ = 5 * (n : ℝ) ^ 4 := by simp [Finset.sum_const]
  have hpow : (3 / 4 : ℝ) ^ (n - 2) = (16 / 9 : ℝ) * (3 / 4 : ℝ) ^ n := by
    have hn_eq : n = (n - 2) + 2 := by omega
    conv_rhs => rw [hn_eq, pow_add]
    ring
  calc (3 / 4 : ℝ) ^ (n - 2) *
        ∑ j ∈ Finset.range 5, ((n - 2).choose j : ℝ) * (3 : ℝ)⁻¹ ^ j
      ≤ (3 / 4 : ℝ) ^ (n - 2) * (5 * (n : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (80 / 9 : ℝ) * (n : ℝ) ^ 4 * (3 / 4 : ℝ) ^ n := by
        rw [hpow]; ring

/-- For any distinct vertices `u ≠ v` in a finite vertex type `V` (`n = Fintype.card V`),
`P(|N_G(u) ∩ N_G(v)| ≤ 4) ≤ (80 / 9) * n ^ 4 * (3 / 4) ^ n`. -/
theorem erdosRenyiMeasure_half_real_commonNeighborCount_le_four_le
    {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) :
    (erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph V | (by classical exact G.commonNeighborCount u v) ≤ 4} ≤
      (80 / 9 : ℝ) * (Fintype.card V : ℝ) ^ 4 * (3 / 4 : ℝ) ^ Fintype.card V := by
  have hn : 2 ≤ Fintype.card V := by
    have : Nontrivial V := ⟨⟨u, v, huv⟩⟩
    exact Fintype.one_lt_card (α := V)
  rw [erdosRenyiMeasure_half_real_commonNeighborCount_le_four huv]
  exact pair_tail_le_const_mul hn

/-- Asymptotic `O(n^4 (3/4)^n)` bound for the `Bin(n - 2, 1/4)` lower-tail sum
`(3 / 4) ^ (n - 2) * ∑ j ∈ Finset.range 5, (n - 2).choose j * 3⁻¹ ^ j`. -/
theorem isBigO_commonNeighborCount_le_four_tail :
    (fun n : ℕ ↦ (3 / 4 : ℝ) ^ (n - 2) *
        ∑ j ∈ Finset.range 5, ((n - 2).choose j : ℝ) * (3 : ℝ)⁻¹ ^ j) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 4 * (3 / 4 : ℝ) ^ n := by
  refine IsBigO.of_bound (80 / 9 : ℝ) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos_lhs : 0 ≤ (3 / 4 : ℝ) ^ (n - 2) *
      ∑ j ∈ Finset.range 5, ((n - 2).choose j : ℝ) * (3 : ℝ)⁻¹ ^ j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hpos_rhs : 0 ≤ (n : ℝ) ^ 4 * (3 / 4 : ℝ) ^ n := by positivity
  rw [Real.norm_of_nonneg hpos_lhs, Real.norm_of_nonneg hpos_rhs, ← mul_assoc]
  exact pair_tail_le_const_mul hn

/-- A finite simple graph `G` has `admissibleAugment G ≠ ⊤` if and only if there exist distinct
non-adjacent vertices `u ≠ v` with at most `4` common neighbors in `G`. -/
theorem admissibleAugment_ne_top_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    admissibleAugment G ≠ ⊤ ↔ ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.commonNeighborCount u v ≤ 4 := by
  constructor
  · intro hne
    by_contra h
    push Not at h
    apply hne
    ext u v
    rw [admissibleAugment_adj, top_adj]
    constructor
    · rintro (hadj | ⟨huv, _⟩)
      · exact hadj.ne
      · exact huv
    · intro huv
      by_cases hadj : G.Adj u v
      · exact Or.inl hadj
      · exact Or.inr ⟨huv, by have := h u v huv hadj; omega⟩
  · rintro ⟨u, v, huv, hnotadj, hle⟩ heq
    have hadj : (admissibleAugment G).Adj u v := by rw [heq, top_adj]; exact huv
    rw [admissibleAugment_adj] at hadj
    rcases hadj with hadj | ⟨_, hge⟩
    · exact hnotadj hadj
    · omega

/-- Union bound over the `(|V|).choose 2` unordered vertex pairs: the probability in `G(V, 1/2)`
that `admissibleAugment G ≠ ⊤` is at most
`((|V|).choose 2) * (3/4)^(|V| - 2) * ∑ j ∈ range 5, (|V| - 2).choose j * 3⁻¹ ^ j`. -/
theorem erdosRenyiMeasure_half_real_admissibleAugment_ne_top_le
    (V : Type*) [Fintype V] :
    (erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph V | admissibleAugment G ≠ ⊤} ≤
      ((Fintype.card V).choose 2 : ℝ) *
        ((3 / 4 : ℝ) ^ (Fintype.card V - 2) *
          ∑ j ∈ Finset.range 5, ((Fintype.card V - 2).choose j : ℝ) * (3 : ℝ)⁻¹ ^ j) := by
  classical
  let ι := {e : Sym2 V // ¬ e.IsDiag}
  let badEdge (e : ι) : Set (SimpleGraph V) :=
    {G : SimpleGraph V | ∃ u v : V, e.1 = s(u, v) ∧ u ≠ v ∧ G.commonNeighborCount u v ≤ 4}
  have hsub : {G : SimpleGraph V | admissibleAugment G ≠ ⊤} ⊆
      ⋃ e ∈ (Finset.univ : Finset ι), badEdge e := by
    intro G hG
    rw [Set.mem_ofPred_eq, admissibleAugment_ne_top_iff] at hG
    obtain ⟨u, v, huv, _, hle⟩ := hG
    let e₀ : ι := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩
    exact Set.mem_biUnion (Finset.mem_univ e₀) ⟨u, v, rfl, huv, hle⟩
  have hbad_prob : ∀ e : ι,
      (erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩).real (badEdge e) =
        (3 / 4 : ℝ) ^ (Fintype.card V - 2) *
          ∑ j ∈ Finset.range 5, ((Fintype.card V - 2).choose j : ℝ) * (3 : ℝ)⁻¹ ^ j := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      have heq_set : badEdge ⟨s(u, v), he⟩ =
          {G : SimpleGraph V | G.commonNeighborCount u v ≤ 4} := by
        ext G
        simp only [badEdge, Set.mem_ofPred_eq, Sym2.eq_iff]
        constructor
        · rintro ⟨a, b, hab, _, hle⟩
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hle
          · rwa [commonNeighborCount_symm]
        · intro hle
          exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, huv, hle⟩
      have hconv : {G : SimpleGraph V | G.commonNeighborCount u v ≤ 4} =
          {G : SimpleGraph V | (by classical exact G.commonNeighborCount u v) ≤ 4} := rfl
      rw [heq_set, hconv, erdosRenyiMeasure_half_real_commonNeighborCount_le_four huv]
  have hcardι : Fintype.card ι = (Fintype.card V).choose 2 := Sym2.card_subtype_not_diag
  calc (erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph V | admissibleAugment G ≠ ⊤}
      ≤ (erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩).real
          (⋃ e ∈ (Finset.univ : Finset ι), badEdge e) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ e ∈ (Finset.univ : Finset ι),
          (erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩).real (badEdge e) :=
        measureReal_biUnion_finset_le Finset.univ badEdge
    _ = ((Fintype.card V).choose 2 : ℝ) *
          ((3 / 4 : ℝ) ^ (Fintype.card V - 2) *
            ∑ j ∈ Finset.range 5, ((Fintype.card V - 2).choose j : ℝ) * (3 : ℝ)⁻¹ ^ j) := by
        rw [Finset.sum_congr rfl fun e _ ↦ hbad_prob e, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hcardι]

private lemma erdosRenyiMeasure_half_real_admissibleAugment_ne_top_le_pow (n : ℕ) :
    (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph (Fin n) | admissibleAugment G ≠ ⊤} ≤
      (80 / 9 : ℝ) * ((n : ℝ) ^ 6 * (3 / 4 : ℝ) ^ n) := by
  by_cases hn : 2 ≤ n
  · have h1 := erdosRenyiMeasure_half_real_admissibleAugment_ne_top_le (Fin n)
    rw [Fintype.card_fin] at h1
    have hcho2 : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast choose_le_pow n 2
    have htail := pair_tail_le_const_mul hn
    have htail_nn : 0 ≤ (3 / 4 : ℝ) ^ (n - 2) *
        ∑ j ∈ Finset.range 5, ((n - 2).choose j : ℝ) * (3 : ℝ)⁻¹ ^ j :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    calc (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real
          {G : SimpleGraph (Fin n) | admissibleAugment G ≠ ⊤}
        ≤ (n.choose 2 : ℝ) *
            ((3 / 4 : ℝ) ^ (n - 2) *
              ∑ j ∈ Finset.range 5, ((n - 2).choose j : ℝ) * (3 : ℝ)⁻¹ ^ j) := h1
      _ ≤ (n : ℝ) ^ 2 * ((80 / 9 : ℝ) * (n : ℝ) ^ 4 * (3 / 4 : ℝ) ^ n) :=
          mul_le_mul hcho2 htail htail_nn (by positivity)
      _ = (80 / 9 : ℝ) * ((n : ℝ) ^ 6 * (3 / 4 : ℝ) ^ n) := by ring
  · have h1 := erdosRenyiMeasure_half_real_admissibleAugment_ne_top_le (Fin n)
    rw [Fintype.card_fin, Nat.choose_eq_zero_of_lt (by omega : n < 2)] at h1
    simp only [Nat.cast_zero, zero_mul] at h1
    exact h1.trans (by positivity)

/-- The failure probability `P(C(G_n) ≠ K_n)` in `erdosRenyiMeasure (Fin n) ⟨1 / 2, _⟩` satisfies
`P(C(G_n) ≠ K_n) = O(n^6 (3/4)^n)` as `n → ∞`. -/
theorem isBigO_erdosRenyiMeasure_admissibleAugment_ne_top :
    (fun n : ℕ ↦ (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph (Fin n) | admissibleAugment G ≠ ⊤}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 6 * (3 / 4 : ℝ) ^ n := by
  refine IsBigO.of_bound (80 / 9 : ℝ) (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (by positivity)]
  exact erdosRenyiMeasure_half_real_admissibleAugment_ne_top_le_pow n

/-- The failure probability `P(C(G_n) ≠ K_n)` in `G(Fin n, 1/2)` satisfies
`P(C(G_n) ≠ K_n) = O(n^6 (3/4)^n)` as `n → ∞`. -/
theorem isBigO_binomialRandom_admissibleAugment_ne_top :
    (fun n : ℕ ↦ (G(Fin n, ⟨1 / 2, by norm_num⟩)).real
        {G : SimpleGraph (Fin n) | admissibleAugment G ≠ ⊤}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ 6 * (3 / 4 : ℝ) ^ n := by
  simpa only [← erdosRenyiMeasure_eq_binomialRandom] using
    isBigO_erdosRenyiMeasure_admissibleAugment_ne_top

/-- As `n → ∞`, `P(C(G_n) ≠ K_n) → 0` under `erdosRenyiMeasure (Fin n) ⟨1 / 2, _⟩`. -/
theorem tendsto_erdosRenyiMeasure_admissibleAugment_ne_top :
    Tendsto (fun n : ℕ ↦ (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph (Fin n) | admissibleAugment G ≠ ⊤})
      atTop (nhds 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (80 / 9 : ℝ) * ((n : ℝ) ^ 6 * (3 / 4 : ℝ) ^ n))
      atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 6
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).const_mul (80 / 9 : ℝ)
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    erdosRenyiMeasure_half_real_admissibleAugment_ne_top_le_pow hlim

/-- As `n → ∞`, `P(C(G_n) ≠ K_n) → 0` under `G(Fin n, 1/2)`. -/
theorem tendsto_binomialRandom_admissibleAugment_ne_top :
    Tendsto (fun n : ℕ ↦ (G(Fin n, ⟨1 / 2, by norm_num⟩)).real
        {G : SimpleGraph (Fin n) | admissibleAugment G ≠ ⊤})
      atTop (nhds 0) := by
  simpa only [← erdosRenyiMeasure_eq_binomialRandom] using
    tendsto_erdosRenyiMeasure_admissibleAugment_ne_top

end TailAndUnionBounds

/-! ### 3. Main Theorems: Almost Every Graph Is Token-Graph Reconstructible -/

section MainTheorems

/-- As `n → ∞`, `P(C(G_n) = K_n) → 1` under `erdosRenyiMeasure (Fin n) ⟨1 / 2, _⟩`. -/
theorem tendsto_erdosRenyiMeasure_admissibleAugment_eq_top :
    Tendsto (fun n : ℕ ↦ (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph (Fin n) | admissibleAugment G = ⊤})
      atTop (nhds 1) := by
  have hsub : Tendsto (fun n : ℕ ↦ 1 -
      (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph (Fin n) | admissibleAugment G ≠ ⊤})
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub tendsto_erdosRenyiMeasure_admissibleAugment_ne_top
  refine hsub.congr fun n ↦ ?_
  have hcompl : {G : SimpleGraph (Fin n) | admissibleAugment G ≠ ⊤} =
      {G : SimpleGraph (Fin n) | admissibleAugment G = ⊤}ᶜ := rfl
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_graph _)]
  ring

/-- As `n → ∞`, `P(C(G_n) = K_n) → 1` under `G(Fin n, 1/2)`. -/
theorem tendsto_binomialRandom_admissibleAugment_eq_top :
    Tendsto (fun n : ℕ ↦ (G(Fin n, ⟨1 / 2, by norm_num⟩)).real
        {G : SimpleGraph (Fin n) | admissibleAugment G = ⊤})
      atTop (nhds 1) := by
  simpa only [← erdosRenyiMeasure_eq_binomialRandom] using
    tendsto_erdosRenyiMeasure_admissibleAugment_eq_top

/-- Almost all labeled simple graphs satisfy `admissibleAugment G = ⊤`. -/
theorem almostAll_admissibleAugment_eq_top :
    AlmostAll (fun G ↦ admissibleAugment G = ⊤) := by
  rw [almostAll_iff]
  exact tendsto_erdosRenyiMeasure_admissibleAugment_eq_top.congr fun n ↦
    erdosRenyiMeasure_half_real (fun G ↦ admissibleAugment G = ⊤) n

/-- Almost every labeled finite simple graph is reconstructible from its token graphs: the fraction
of labeled simple graphs on `Fin n` satisfying `TokenGraphReconstructible` tends to `1` as
`n → ∞`. -/
theorem almostAll_tokenGraphReconstructible.{v} :
    AlmostAll (fun G ↦ TokenGraphReconstructible.{0, v} G) :=
  almostAll_mono almostAll_admissibleAugment_eq_top fun _ hG ↦
    tokenGraphReconstructible_of_admissibleAugment_eq_top hG

/-- In the Erdős–Rényi random graph `erdosRenyiMeasure (Fin n) ⟨1 / 2, _⟩`, the probability that
`G_n` satisfies `TokenGraphReconstructible` tends to `1` as `n → ∞`. -/
theorem tendsto_erdosRenyiMeasure_tokenGraphReconstructible.{v} :
    Tendsto (fun n : ℕ ↦ (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph (Fin n) | TokenGraphReconstructible.{0, v} G})
      atTop (nhds 1) :=
  (almostAll_iff.mp almostAll_tokenGraphReconstructible.{v}).congr fun n ↦
    (erdosRenyiMeasure_half_real (fun G ↦ TokenGraphReconstructible.{0, v} G) n).symm

/-- In Mathlib's binomial random graph `G(Fin n, 1/2)`, the probability that `G_n` satisfies
`TokenGraphReconstructible` tends to `1` as `n → ∞`. -/
theorem tendsto_binomialRandom_tokenGraphReconstructible.{v} :
    Tendsto (fun n : ℕ ↦ (G(Fin n, ⟨1 / 2, by norm_num⟩)).real
        {G : SimpleGraph (Fin n) | TokenGraphReconstructible.{0, v} G})
      atTop (nhds 1) := by
  simpa only [← erdosRenyiMeasure_eq_binomialRandom] using
    tendsto_erdosRenyiMeasure_tokenGraphReconstructible.{v}

end MainTheorems

end Papers.arxiv_2608_22094
