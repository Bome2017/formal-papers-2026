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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Large Crossings and Giant Components in Random Bipartite Graphs

This module formalizes the cross-edge and large-component lemmas for the binomial random bipartite
graph $G(n, n, p)$ from Xiao-Chuan Liu and Xu Yang's paper *"Exact three-component covers in
2-coloured random bipartite graphs"* (`arXiv:2609.17567`):

1. **Cross-edge sets, counts, and induced bipartite subgraphs**:
   `crossEdgeSet`, `crossEdgeCount`, basic emptiness/nonemptiness and monotonicity API, and
   `inducedBipartiteGraph G X Y` restricting `G ⊓ completeBipartiteGraph (Fin n) (Fin n)` to
   `X ⊕ Y`.
2. **No large empty crossings**:
   `no_large_crossings` shows that whenever `p n / sqrt (log n / n) → ∞` and `c > 0`, with high
   probability every pair `X, Y ⊆ Fin n` with `|X|, |Y| ≥ c * sqrt (n * log n)` spans at least one
   cross-edge.
3. **Large connected component in every dense pair**:
   `ncard_compl_supp_inducedBipartiteGraph` decomposes the complement of a connected component of
   `inducedBipartiteGraph G X Y` into left and right complements, and `big_component` shows that
   with high probability every pair `X, Y ⊆ Fin n` with `|X|, |Y| ≥ 100 * c₀ * sqrt (n * log n)`
   induces a bipartite subgraph containing a connected component missing at most
   `c₀ * sqrt (n * log n)` vertices.

## Main declarations

- `Papers.arxiv_2609_17567.crossEdgeSet`, `Papers.arxiv_2609_17567.crossEdgeCount`,
  `Papers.arxiv_2609_17567.one_le_crossEdgeCount_iff`,
  `Papers.arxiv_2609_17567.crossEdgeCount_eq_zero_iff`,
  `Papers.arxiv_2609_17567.crossEdgeCount_mono`
- `Papers.arxiv_2609_17567.inducedBipartiteGraph`,
  `Papers.arxiv_2609_17567.inducedBipartiteGraph_adj_inl_inl`,
  `Papers.arxiv_2609_17567.inducedBipartiteGraph_adj_inr_inr`,
  `Papers.arxiv_2609_17567.inducedBipartiteGraph_adj_inl_inr`,
  `Papers.arxiv_2609_17567.inducedBipartiteGraph_adj_inr_inl`
- `Papers.arxiv_2609_17567.no_large_crossings`
- `Papers.arxiv_2609_17567.ncard_compl_supp_inducedBipartiteGraph`
- `Papers.arxiv_2609_17567.big_component`

## Source correspondence

`3cps725.tex` (Section "Proof of the Theorem"):
- No large crossings: `Papers.arxiv_2609_17567.no_large_crossings`
- Large connected component in every dense pair:
  `Papers.arxiv_2609_17567.big_component`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_17567

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped Finset Topology

/-! ### 1. Cross-Edge Sets, Counts, and Induced Bipartite Subgraphs -/

section CrossEdgesAndInduced

/-- The set of cross-edges of `G : SimpleGraph (Fin n ⊕ Fin n)` with left endpoint in `X` and
right endpoint in `Y`. -/
@[expose] def crossEdgeSet {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) (X Y : Finset (Fin n)) :
    Set (Fin n × Fin n) :=
  {xy | xy.1 ∈ X ∧ xy.2 ∈ Y ∧ G.Adj (Sum.inl xy.1) (Sum.inr xy.2)}

/-- Definitional unfolding of `crossEdgeSet`. -/
theorem crossEdgeSet_def {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) (X Y : Finset (Fin n)) :
    crossEdgeSet G X Y = {xy | xy.1 ∈ X ∧ xy.2 ∈ Y ∧ G.Adj (Sum.inl xy.1) (Sum.inr xy.2)} :=
  rfl

/-- Membership characterization for `crossEdgeSet`. -/
@[simp, grind =]
theorem mem_crossEdgeSet {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) (X Y : Finset (Fin n))
    (xy : Fin n × Fin n) :
    xy ∈ crossEdgeSet G X Y ↔ xy.1 ∈ X ∧ xy.2 ∈ Y ∧ G.Adj (Sum.inl xy.1) (Sum.inr xy.2) :=
  Iff.rfl

/-- The number of cross-edges of `G : SimpleGraph (Fin n ⊕ Fin n)` between `X` and `Y`. -/
@[expose] noncomputable def crossEdgeCount {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (X Y : Finset (Fin n)) : ℕ :=
  (crossEdgeSet G X Y).ncard

/-- Definitional unfolding of `crossEdgeCount`. -/
theorem crossEdgeCount_def {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) (X Y : Finset (Fin n)) :
    crossEdgeCount G X Y = (crossEdgeSet G X Y).ncard :=
  rfl

/-- `crossEdgeSet G X Y` is finite since `X` and `Y` are finite sets. -/
theorem crossEdgeSet_finite {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n)) (X Y : Finset (Fin n)) :
    (crossEdgeSet G X Y).Finite :=
  (X ×ˢ Y).finite_toSet.subset fun _ hxy ↦
    Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hxy.1, hxy.2.1⟩)

/-- `crossEdgeCount G X Y = 0` if and only if `G` has no cross-edge between `X` and `Y`. -/
theorem crossEdgeCount_eq_zero_iff {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (X Y : Finset (Fin n)) :
    crossEdgeCount G X Y = 0 ↔ ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  rw [crossEdgeCount_def, Set.ncard_eq_zero (crossEdgeSet_finite G X Y),
    Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h x hx y hy hadj ↦ h ⟨x, y⟩ ⟨hx, hy, hadj⟩,
    fun h xy hxy ↦ h xy.1 hxy.1 xy.2 hxy.2.1 hxy.2.2⟩

/-- `1 ≤ crossEdgeCount G X Y` if and only if `G` has at least one cross-edge between `X` and
`Y`. -/
theorem one_le_crossEdgeCount_iff {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (X Y : Finset (Fin n)) :
    1 ≤ crossEdgeCount G X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, G.Adj (Sum.inl x) (Sum.inr y) := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, crossEdgeCount_eq_zero_iff]
  push Not
  rfl

/-- Monotonicity of `crossEdgeCount` with respect to subset inclusion in both parts. -/
theorem crossEdgeCount_mono {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    {X₁ X₂ Y₁ Y₂ : Finset (Fin n)} (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    crossEdgeCount G X₁ Y₁ ≤ crossEdgeCount G X₂ Y₂ :=
  Set.ncard_le_ncard (fun _ hxy ↦ ⟨hX hxy.1, hY hxy.2.1, hxy.2.2⟩)
    (crossEdgeSet_finite G X₂ Y₂)

/-- The induced bipartite subgraph of `G : SimpleGraph (Fin n ⊕ Fin n)` on vertex parts `X` and
`Y`, obtained by restricting `G ⊓ completeBipartiteGraph (Fin n) (Fin n)` along
`Sum.map Subtype.val Subtype.val`. -/
@[expose] def inducedBipartiteGraph {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (X Y : Finset (Fin n)) : SimpleGraph (X ⊕ Y) :=
  (G ⊓ completeBipartiteGraph (Fin n) (Fin n)).comap (Sum.map Subtype.val Subtype.val)

/-- Definitional unfolding of `inducedBipartiteGraph`. -/
theorem inducedBipartiteGraph_def {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (X Y : Finset (Fin n)) :
    inducedBipartiteGraph G X Y =
      (G ⊓ completeBipartiteGraph (Fin n) (Fin n)).comap (Sum.map Subtype.val Subtype.val) :=
  rfl

/-- Adjacency characterization for `inducedBipartiteGraph`. -/
theorem inducedBipartiteGraph_adj {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (X Y : Finset (Fin n)) (u v : X ⊕ Y) :
    (inducedBipartiteGraph G X Y).Adj u v ↔
      G.Adj (Sum.map Subtype.val Subtype.val u) (Sum.map Subtype.val Subtype.val v) ∧
        (completeBipartiteGraph (Fin n) (Fin n)).Adj
          (Sum.map Subtype.val Subtype.val u) (Sum.map Subtype.val Subtype.val v) :=
  Iff.rfl

/-- `inducedBipartiteGraph G X Y` has no edges within the left part `X`. -/
@[simp]
theorem inducedBipartiteGraph_adj_inl_inl {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (X Y : Finset (Fin n)) (x₁ x₂ : X) :
    ¬ (inducedBipartiteGraph G X Y).Adj (Sum.inl x₁) (Sum.inl x₂) := by
  simp [inducedBipartiteGraph_adj]

/-- `inducedBipartiteGraph G X Y` has no edges within the right part `Y`. -/
@[simp]
theorem inducedBipartiteGraph_adj_inr_inr {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (X Y : Finset (Fin n)) (y₁ y₂ : Y) :
    ¬ (inducedBipartiteGraph G X Y).Adj (Sum.inr y₁) (Sum.inr y₂) := by
  simp [inducedBipartiteGraph_adj]

/-- Cross-edges from `X` to `Y` in `inducedBipartiteGraph G X Y` coincide with those in `G`. -/
@[simp]
theorem inducedBipartiteGraph_adj_inl_inr {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (X Y : Finset (Fin n)) (x : X) (y : Y) :
    (inducedBipartiteGraph G X Y).Adj (Sum.inl x) (Sum.inr y) ↔
      G.Adj (Sum.inl x.1) (Sum.inr y.1) := by
  simp [inducedBipartiteGraph_adj]

/-- Cross-edges from `Y` to `X` in `inducedBipartiteGraph G X Y` coincide with those in `G`. -/
@[simp]
theorem inducedBipartiteGraph_adj_inr_inl {n : ℕ} (G : SimpleGraph (Fin n ⊕ Fin n))
    (X Y : Finset (Fin n)) (y : Y) (x : X) :
    (inducedBipartiteGraph G X Y).Adj (Sum.inr y) (Sum.inl x) ↔
      G.Adj (Sum.inl x.1) (Sum.inr y.1) := by
  simp [inducedBipartiteGraph_adj, G.adj_comm]

end CrossEdgesAndInduced

/-! ### 2. Absence of Large Empty Crossings -/

section NoLargeCrossings

private lemma finite_simpleGraph_fin_sum (n : ℕ) : Finite (SimpleGraph (Fin n ⊕ Fin n)) := by
  classical
  exact Finite.of_injective SimpleGraph.Adj SimpleGraph.adj_injective

private lemma sum_pow_finset_le_exp_one {n : ℕ} (hn : 0 < n) :
    ∑ X : Finset (Fin n), ((n : ℝ)⁻¹) ^ X.card ≤ Real.exp 1 := by
  let r : ℝ := (n : ℝ)⁻¹
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ X : Finset (Fin n), r ^ X.card = (r + 1) ^ n := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Finset (Fin n))))
      (g := Finset.card) (t := Finset.range (n + 1))
      (fun X _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ X)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : Finset.univ.filter (fun X : Finset (Fin n) ↦ X.card = k) =
        (Finset.univ : Finset (Fin n)).powersetCard k := by
      ext X
      simp [Finset.mem_powersetCard]
    rw [Finset.sum_congr rfl (fun X hX ↦ by rw [(Finset.mem_filter.mp hX).2]),
      Finset.sum_const, hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hsum]
  calc (r + 1) ^ n
      ≤ (Real.exp r) ^ n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp r) n
    _ = Real.exp ((n : ℝ) * r) := (Real.exp_nat_mul r n).symm
    _ = Real.exp 1 := by simp [r, hn_pos.ne']

private lemma exp_neg_mul_le_inv_pow {n x y : ℕ} {q s : ℝ} (hn : 0 < n)
    (hs1 : 1 ≤ s) (hsx : s ≤ (x : ℝ)) (hsy : s ≤ (y : ℝ)) (hq : 0 ≤ q)
    (hqs : 6 * Real.log n ≤ q * s) :
    Real.exp (-q * ((x * y : ℕ) : ℝ)) ≤
      ((n : ℝ)⁻¹) ^ x * ((n : ℝ)⁻¹) ^ y * ((n : ℝ)⁻¹) ^ 4 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hqy : 6 * Real.log n ≤ q * (y : ℝ) := hqs.trans (mul_le_mul_of_nonneg_left hsy hq)
  have hqx : 6 * Real.log n ≤ q * (x : ℝ) := hqs.trans (mul_le_mul_of_nonneg_left hsx hq)
  have hx_le : Real.log n - (1 / 2 : ℝ) * (q * (y : ℝ)) ≤ -2 * Real.log n := by linarith
  have hy_le : Real.log n - (1 / 2 : ℝ) * (q * (x : ℝ)) ≤ -2 * Real.log n := by linarith
  have hxy2 : (2 : ℝ) ≤ (x : ℝ) + (y : ℝ) := by linarith
  have harg : -q * ((x * y : ℕ) : ℝ) ≤
      -((x : ℝ) * Real.log n) + (-((y : ℝ) * Real.log n) + -(4 * Real.log n)) := by
    have hx_nonneg : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hy_nonneg : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    have hmul1 : (x : ℝ) * (Real.log n - (1 / 2 : ℝ) * (q * (y : ℝ))) ≤
        (x : ℝ) * (-2 * Real.log n) := mul_le_mul_of_nonneg_left hx_le hx_nonneg
    have hmul2 : (y : ℝ) * (Real.log n - (1 / 2 : ℝ) * (q * (x : ℝ))) ≤
        (y : ℝ) * (-2 * Real.log n) := mul_le_mul_of_nonneg_left hy_le hy_nonneg
    have hmul4 : 4 * Real.log n ≤ 2 * ((x : ℝ) + (y : ℝ)) * Real.log n := by
      have : (4 : ℝ) ≤ 2 * ((x : ℝ) + (y : ℝ)) := by linarith
      exact mul_le_mul_of_nonneg_right this hlog_nonneg
    push_cast
    linarith
  have hpow_eq : ∀ k : ℕ, Real.exp (-((k : ℝ) * Real.log n)) = ((n : ℝ)⁻¹) ^ k := fun k ↦ by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, inv_pow]
  calc Real.exp (-q * ((x * y : ℕ) : ℝ))
      ≤ Real.exp (-((x : ℝ) * Real.log n) + (-((y : ℝ) * Real.log n) + -(4 * Real.log n))) :=
        Real.exp_le_exp.mpr harg
    _ = Real.exp (-((x : ℝ) * Real.log n)) *
          (Real.exp (-((y : ℝ) * Real.log n)) * Real.exp (-(4 * Real.log n))) := by
        rw [Real.exp_add, Real.exp_add]
    _ = ((n : ℝ)⁻¹) ^ x * ((n : ℝ)⁻¹) ^ y * ((n : ℝ)⁻¹) ^ 4 := by
        have h4 : (4 : ℝ) * Real.log n = ((4 : ℕ) : ℝ) * Real.log n := by norm_num
        rw [hpow_eq x, hpow_eq y, h4, hpow_eq 4, mul_assoc]

/-- **No large crossings**: if `c > 0` and `(p n) / sqrt (log n / n) → ∞`, then with high
probability every pair of subsets `X, Y ⊆ Fin n` of size at least `c * sqrt (n * log n)` spans at
least one cross-edge in `bipartiteRandom (Fin n) (Fin n) (p n)`. -/
theorem no_large_crossings {c : ℝ} (hc : 0 < c) {p : ℕ → unitInterval}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) / Real.sqrt (Real.log n / n))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real
        {G : SimpleGraph (Fin n ⊕ Fin n) |
          ∀ X Y : Finset (Fin n),
            c * Real.sqrt (n * Real.log n) ≤ (X.card : ℝ) →
            c * Real.sqrt (n * Real.log n) ≤ (Y.card : ℝ) →
            1 ≤ crossEdgeCount G X Y})
      Filter.atTop (nhds 1) := by
  classical
  let s : ℕ → ℝ := fun n ↦ c * Real.sqrt (n * Real.log n)
  let good : (n : ℕ) → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n ⊕ Fin n) |
      ∀ X Y : Finset (Fin n), s n ≤ (X.card : ℝ) → s n ≤ (Y.card : ℝ) →
        1 ≤ crossEdgeCount G X Y}
  have hcompl_tendsto :
      Tendsto (fun n : ℕ ↦ (bipartiteRandom (Fin n) (Fin n) (p n)).real (good n)ᶜ)
        atTop (nhds 0) := by
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hp (6 / c)
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((1 / c) ^ 2)
    let N : ℕ := max 3 (max N₁ N₂)
    have hbound : ∀ n ≥ N,
        (bipartiteRandom (Fin n) (Fin n) (p n)).real (good n)ᶜ ≤
          Real.exp 1 * Real.exp 1 * ((n : ℝ)⁻¹) ^ 4 := by
      intro n hn
      have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hlog_gt_one : 1 < Real.log n := by
        have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      have hlog_pos : 0 < Real.log n := zero_lt_one.trans hlog_gt_one
      have hs1 : 1 ≤ s n := by
        have hsq_le : (1 / c) ^ 2 ≤ (n : ℝ) * Real.log n := by
          have h1 : (1 / c) ^ 2 ≤ (n : ℝ) := le_trans hN₂ (by exact_mod_cast hn2)
          have h2 : (n : ℝ) ≤ (n : ℝ) * Real.log n :=
            le_mul_of_one_le_right hn_pos.le hlog_gt_one.le
          exact h1.trans h2
        have hsqrt : 1 / c ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / c)]
          exact Real.sqrt_le_sqrt hsq_le
        calc (1 : ℝ) = c * (1 / c) := by field_simp [hc.ne']
          _ ≤ c * Real.sqrt ((n : ℝ) * Real.log n) := mul_le_mul_of_nonneg_left hsqrt hc.le
      have hps : 6 * Real.log n ≤ (p n : ℝ) * s n := by
        have hsqrt_pos : 0 < Real.sqrt (Real.log n / n) := Real.sqrt_pos.mpr (by positivity)
        have hp_ge : 6 / c * Real.sqrt (Real.log n / n) ≤ (p n : ℝ) :=
          (le_div_iff₀ hsqrt_pos).mp (hN₁ n hn1)
        have hmul : (6 / c * Real.sqrt (Real.log n / n)) * (c * Real.sqrt (n * Real.log n)) ≤
            (p n : ℝ) * s n :=
          mul_le_mul_of_nonneg_right hp_ge (by positivity)
        have hcalc : (6 / c * Real.sqrt (Real.log n / n)) * (c * Real.sqrt (n * Real.log n)) =
            6 * Real.log n := by
          calc (6 / c * Real.sqrt (Real.log n / n)) * (c * Real.sqrt (n * Real.log n))
              = (6 / c * c) * (Real.sqrt (Real.log n / n) * Real.sqrt (n * Real.log n)) := by ring
            _ = 6 * Real.sqrt ((Real.log n / n) * (n * Real.log n)) := by
                rw [div_mul_cancel₀ _ hc.ne', ← Real.sqrt_mul (by positivity)]
            _ = 6 * Real.sqrt ((Real.log n) ^ 2) := by
                congr 2; field_simp [hn_pos.ne']
            _ = 6 * Real.log n := by rw [Real.sqrt_sq hlog_pos.le]
        exact hcalc ▸ hmul
      let pairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
        ((Finset.univ : Finset (Finset (Fin n))) ×ˢ Finset.univ).filter
          (fun XY ↦ s n ≤ (XY.1.card : ℝ) ∧ s n ≤ (XY.2.card : ℝ))
      have hcompl_eq : (good n)ᶜ =
          ⋃ XY ∈ pairs, {G : SimpleGraph (Fin n ⊕ Fin n) |
            ∀ x ∈ XY.1, ∀ y ∈ XY.2, ¬ G.Adj (Sum.inl x) (Sum.inr y)} := by
        ext G
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, good, not_forall, not_le,
          Nat.lt_one_iff, crossEdgeCount_eq_zero_iff, Set.mem_iUnion, Finset.mem_filter,
          Finset.mem_product, Finset.mem_univ, true_and, exists_prop, Prod.exists, pairs]
        tauto
      rw [hcompl_eq]
      refine (measureReal_biUnion_finset_le pairs _).trans ?_
      have hterm : ∀ XY ∈ pairs,
          (bipartiteRandom (Fin n) (Fin n) (p n)).real
              {G : SimpleGraph (Fin n ⊕ Fin n) |
                ∀ x ∈ XY.1, ∀ y ∈ XY.2, ¬ G.Adj (Sum.inl x) (Sum.inr y)} ≤
            ((n : ℝ)⁻¹) ^ XY.1.card * ((n : ℝ)⁻¹) ^ XY.2.card * ((n : ℝ)⁻¹) ^ 4 := by
        intro XY hXY
        rw [Finset.mem_filter] at hXY
        exact (bipartiteRandom_real_crossEdges_empty_le_exp (p n) XY.1 XY.2).trans
          (exp_neg_mul_le_inv_pow (by omega) hs1 hXY.2.1 hXY.2.2 (p n).2.1 hps)
      refine (Finset.sum_le_sum hterm).trans ?_
      have hsum_le :
          ∑ XY ∈ pairs, ((n : ℝ)⁻¹) ^ XY.1.card * ((n : ℝ)⁻¹) ^ XY.2.card * ((n : ℝ)⁻¹) ^ 4 ≤
            ∑ XY ∈ (Finset.univ : Finset (Finset (Fin n))) ×ˢ
                (Finset.univ : Finset (Finset (Fin n))),
              ((n : ℝ)⁻¹) ^ XY.1.card * ((n : ℝ)⁻¹) ^ XY.2.card * ((n : ℝ)⁻¹) ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      refine hsum_le.trans ?_
      rw [Finset.sum_product]
      dsimp only
      have heq :
          (∑ x : Finset (Fin n), ∑ y : Finset (Fin n),
              ((n : ℝ)⁻¹) ^ x.card * ((n : ℝ)⁻¹) ^ y.card * ((n : ℝ)⁻¹) ^ 4) =
            (∑ X : Finset (Fin n), ((n : ℝ)⁻¹) ^ X.card) *
              (∑ Y : Finset (Fin n), ((n : ℝ)⁻¹) ^ Y.card) * ((n : ℝ)⁻¹) ^ 4 := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [heq]
      have h1 := sum_pow_finset_le_exp_one (n := n) (by omega)
      have hpos1 : (0 : ℝ) ≤ ∑ X : Finset (Fin n), ((n : ℝ)⁻¹) ^ X.card :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hpos4 : (0 : ℝ) ≤ ((n : ℝ)⁻¹) ^ 4 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h1 hpos1 (Real.exp_pos 1).le) hpos4
    have hlim : Tendsto (fun n : ℕ ↦ Real.exp 1 * Real.exp 1 * ((n : ℝ)⁻¹) ^ 4)
        atTop (nhds 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using (hinv.pow 4).const_mul (Real.exp 1 * Real.exp 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n ↦ measureReal_nonneg (s := (good n)ᶜ))
      (eventually_atTop.mpr ⟨N, hbound⟩)
  have hgood_eq :
      (fun n : ℕ ↦ (bipartiteRandom (Fin n) (Fin n) (p n)).real (good n)) =
        (fun n : ℕ ↦ 1 - (bipartiteRandom (Fin n) (Fin n) (p n)).real (good n)ᶜ) := by
    funext n
    have : Finite (SimpleGraph (Fin n ⊕ Fin n)) := finite_simpleGraph_fin_sum n
    have hmeas : MeasurableSet (good n) := (Set.toFinite (good n)).measurableSet
    linarith [probReal_compl_eq_one_sub (μ := bipartiteRandom (Fin n) (Fin n) (p n)) hmeas]
  dsimp [good] at hgood_eq
  rw [hgood_eq]
  simpa using tendsto_const_nhds.sub hcompl_tendsto

end NoLargeCrossings

/-! ### 3. Large Connected Component in Every Dense Pair -/

section BigComponent

/-- The cardinality of the complement of a connected component `C` of `inducedBipartiteGraph G X Y`
equals the sum of the cardinalities of the missing vertices in `X` and in `Y`. -/
theorem ncard_compl_supp_inducedBipartiteGraph {n : ℕ}
    (G : SimpleGraph (Fin n ⊕ Fin n)) (X Y : Finset (Fin n))
    (C : (inducedBipartiteGraph G X Y).ConnectedComponent) :
    (C.suppᶜ : Set (X ⊕ Y)).ncard =
      ({x : Fin n | ∃ hx : x ∈ X, Sum.inl ⟨x, hx⟩ ∉ C.supp}).ncard +
      ({y : Fin n | ∃ hy : y ∈ Y, Sum.inr ⟨y, hy⟩ ∉ C.supp}).ncard := by
  let L : Set X := {x : X | Sum.inl x ∉ C.supp}
  let R : Set Y := {y : Y | Sum.inr y ∉ C.supp}
  have hunion : (C.suppᶜ : Set (X ⊕ Y)) = (Sum.inl '' L) ∪ (Sum.inr '' R) := by
    ext v
    rcases v with x | y <;> simp [L, R]
  have hdisj : Disjoint (Sum.inl '' L) (Sum.inr '' R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
    cases h
  have hL_img : (Subtype.val '' L : Set (Fin n)) =
      {x : Fin n | ∃ hx : x ∈ X, Sum.inl ⟨x, hx⟩ ∉ C.supp} := by
    ext x
    simp [L]
  have hR_img : (Subtype.val '' R : Set (Fin n)) =
      {y : Fin n | ∃ hy : y ∈ Y, Sum.inr ⟨y, hy⟩ ∉ C.supp} := by
    ext y
    simp [R]
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective L Sum.inl_injective,
    Set.ncard_image_of_injective R Sum.inr_injective,
    ← hL_img, ← hR_img,
    Set.ncard_image_of_injective L Subtype.val_injective,
    Set.ncard_image_of_injective R Subtype.val_injective]

private lemma exists_big_component_of_no_large_crossings {n : ℕ}
    (G : SimpleGraph (Fin n ⊕ Fin n)) {m : ℝ} (hm : 0 < m)
    (hcross : ∀ X' Y' : Finset (Fin n),
      m ≤ (X'.card : ℝ) → m ≤ (Y'.card : ℝ) → 1 ≤ crossEdgeCount G X' Y')
    (X Y : Finset (Fin n)) (hX : 200 * m ≤ (X.card : ℝ)) (hY : 200 * m ≤ (Y.card : ℝ)) :
    ∃ C : (inducedBipartiteGraph G X Y).ConnectedComponent,
      ((C.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) ≤ 2 * m := by
  classical
  let H := inducedBipartiteGraph G X Y
  let compLeft : H.ConnectedComponent → Finset (Fin n) :=
    fun D ↦ Finset.univ.filter fun x : Fin n ↦
      ∃ hx : x ∈ X, H.connectedComponentMk (Sum.inl ⟨x, hx⟩) = D
  let compRight : H.ConnectedComponent → Finset (Fin n) :=
    fun D ↦ Finset.univ.filter fun y : Fin n ↦
      ∃ hy : y ∈ Y, H.connectedComponentMk (Sum.inr ⟨y, hy⟩) = D
  let unionLeft : Finset H.ConnectedComponent → Finset (Fin n) :=
    fun S ↦ Finset.univ.filter fun x : Fin n ↦
      ∃ hx : x ∈ X, H.connectedComponentMk (Sum.inl ⟨x, hx⟩) ∈ S
  let unionRight : Finset H.ConnectedComponent → Finset (Fin n) :=
    fun S ↦ Finset.univ.filter fun y : Fin n ↦
      ∃ hy : y ∈ Y, H.connectedComponentMk (Sum.inr ⟨y, hy⟩) ∈ S
  have hcompLeft_sub : ∀ D, compLeft D ⊆ X := by
    intro D x hx
    exact (Finset.mem_filter.mp hx).2.1
  have hcompRight_sub : ∀ D, compRight D ⊆ Y := by
    intro D y hy
    exact (Finset.mem_filter.mp hy).2.1
  have hunionLeft_sub : ∀ S, unionLeft S ⊆ X := by
    intro S x hx
    exact (Finset.mem_filter.mp hx).2.1
  have hunionRight_sub : ∀ S, unionRight S ⊆ Y := by
    intro S y hy
    exact (Finset.mem_filter.mp hy).2.1
  have hunionLeft_singleton : ∀ D, unionLeft {D} = compLeft D := by
    intro D
    ext x
    simp [unionLeft, compLeft]
  have hunionRight_singleton : ∀ D, unionRight {D} = compRight D := by
    intro D
    ext y
    simp [unionRight, compRight]
  have hno_edge_LR : ∀ S : Finset H.ConnectedComponent,
      crossEdgeCount G (unionLeft S) (Y \ unionRight S) = 0 := by
    intro S
    rw [crossEdgeCount_eq_zero_iff]
    intro x hx y hy hadj
    obtain ⟨_, hxX, hxS⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_sdiff, Finset.mem_filter] at hy
    have hyY : y ∈ Y := hy.1
    have hyNotS : H.connectedComponentMk (Sum.inr ⟨y, hyY⟩) ∉ S :=
      fun h ↦ hy.2 ⟨Finset.mem_univ _, hyY, h⟩
    have hadjH : H.Adj (Sum.inl ⟨x, hxX⟩) (Sum.inr ⟨y, hyY⟩) :=
      (inducedBipartiteGraph_adj_inl_inr G X Y ⟨x, hxX⟩ ⟨y, hyY⟩).mpr hadj
    have hcomp_eq : H.connectedComponentMk (Sum.inl ⟨x, hxX⟩) =
        H.connectedComponentMk (Sum.inr ⟨y, hyY⟩) :=
      SimpleGraph.ConnectedComponent.eq.mpr hadjH.reachable
    exact hyNotS (hcomp_eq ▸ hxS)
  have hno_edge_RL : ∀ S : Finset H.ConnectedComponent,
      crossEdgeCount G (X \ unionLeft S) (unionRight S) = 0 := by
    intro S
    rw [crossEdgeCount_eq_zero_iff]
    intro x hx y hy hadj
    rw [Finset.mem_sdiff, Finset.mem_filter] at hx
    have hxX : x ∈ X := hx.1
    have hxNotS : H.connectedComponentMk (Sum.inl ⟨x, hxX⟩) ∉ S :=
      fun h ↦ hx.2 ⟨Finset.mem_univ _, hxX, h⟩
    obtain ⟨_, hyY, hyS⟩ := Finset.mem_filter.mp hy
    have hadjH : H.Adj (Sum.inl ⟨x, hxX⟩) (Sum.inr ⟨y, hyY⟩) :=
      (inducedBipartiteGraph_adj_inl_inr G X Y ⟨x, hxX⟩ ⟨y, hyY⟩).mpr hadj
    have hcomp_eq : H.connectedComponentMk (Sum.inl ⟨x, hxX⟩) =
        H.connectedComponentMk (Sum.inr ⟨y, hyY⟩) :=
      SimpleGraph.ConnectedComponent.eq.mpr hadjH.reachable
    exact hxNotS (hcomp_eq.symm ▸ hyS)
  have hsdiff_lt_of_LR : ∀ S : Finset H.ConnectedComponent,
      m ≤ ((unionLeft S).card : ℝ) → ((Y \ unionRight S).card : ℝ) < m := by
    intro S hSL
    by_contra! hYR
    have h1 := hcross (unionLeft S) (Y \ unionRight S) hSL hYR
    rw [hno_edge_LR S] at h1
    omega
  have hsdiff_lt_of_RL : ∀ S : Finset H.ConnectedComponent,
      m ≤ ((unionRight S).card : ℝ) → ((X \ unionLeft S).card : ℝ) < m := by
    intro S hSR
    by_contra! hXL
    have h1 := hcross (X \ unionLeft S) (unionRight S) hXL hSR
    rw [hno_edge_RL S] at h1
    omega
  have hcompl_bound : ∀ D : H.ConnectedComponent,
      ((D.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) ≤
        ((X \ compLeft D).card : ℝ) + ((Y \ compRight D).card : ℝ) := by
    intro D
    have hL : {x : Fin n | ∃ hx : x ∈ X, Sum.inl ⟨x, hx⟩ ∉ D.supp} =
        ((X \ compLeft D : Finset (Fin n)) : Set (Fin n)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and, SimpleGraph.ConnectedComponent.mem_supp_iff, compLeft]
      tauto
    have hR : {y : Fin n | ∃ hy : y ∈ Y, Sum.inr ⟨y, hy⟩ ∉ D.supp} =
        ((Y \ compRight D : Finset (Fin n)) : Set (Fin n)) := by
      ext y
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and, SimpleGraph.ConnectedComponent.mem_supp_iff, compRight]
      tauto
    rw [ncard_compl_supp_inducedBipartiteGraph G X Y D, hL, hR,
      Set.ncard_coe_finset, Set.ncard_coe_finset]
    push_cast
    exact le_rfl
  by_cases hbig : ∃ C : H.ConnectedComponent,
      m ≤ ((compLeft C).card : ℝ) ∨ m ≤ ((compRight C).card : ℝ)
  · obtain ⟨C, hC | hC⟩ := hbig
    · have hYL : ((Y \ compRight C).card : ℝ) < m := by
        rw [← hunionRight_singleton C]
        exact hsdiff_lt_of_LR {C} (by simpa [hunionLeft_singleton] using hC)
      have hCR : m ≤ ((compRight C).card : ℝ) := by
        have hsub_card : (compRight C).card + (Y \ compRight C).card = Y.card := by
          have hs : (Y \ compRight C).card = Y.card - (compRight C ∩ Y).card :=
            Finset.card_sdiff
          rw [Finset.inter_eq_left.mpr (hcompRight_sub C)] at hs
          have hl := Finset.card_le_card (hcompRight_sub C)
          omega
        have hcast : ((compRight C).card : ℝ) + ((Y \ compRight C).card : ℝ) = (Y.card : ℝ) := by
          exact_mod_cast hsub_card
        linarith
      have hXL : ((X \ compLeft C).card : ℝ) < m := by
        rw [← hunionLeft_singleton C]
        exact hsdiff_lt_of_RL {C} (by simpa [hunionRight_singleton] using hCR)
      exact ⟨C, (hcompl_bound C).trans (by linarith)⟩
    · have hXL : ((X \ compLeft C).card : ℝ) < m := by
        rw [← hunionLeft_singleton C]
        exact hsdiff_lt_of_RL {C} (by simpa [hunionRight_singleton] using hC)
      have hCL : m ≤ ((compLeft C).card : ℝ) := by
        have hsub_card : (compLeft C).card + (X \ compLeft C).card = X.card := by
          have hs : (X \ compLeft C).card = X.card - (compLeft C ∩ X).card :=
            Finset.card_sdiff
          rw [Finset.inter_eq_left.mpr (hcompLeft_sub C)] at hs
          have hl := Finset.card_le_card (hcompLeft_sub C)
          omega
        have hcast : ((compLeft C).card : ℝ) + ((X \ compLeft C).card : ℝ) = (X.card : ℝ) := by
          exact_mod_cast hsub_card
        linarith
      have hYL : ((Y \ compRight C).card : ℝ) < m := by
        rw [← hunionRight_singleton C]
        exact hsdiff_lt_of_LR {C} (by simpa [hunionLeft_singleton] using hCL)
      exact ⟨C, (hcompl_bound C).trans (by linarith)⟩
  · push Not at hbig
    exfalso
    let allComps : Finset H.ConnectedComponent := Finset.univ.image H.connectedComponentMk
    let smallSets : Finset (Finset H.ConnectedComponent) :=
      allComps.powerset.filter fun S ↦ ((unionLeft S).card : ℝ) < m
    have hempty_mem : ∅ ∈ smallSets := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
      have hu : unionLeft ∅ = ∅ := by
        ext x
        simp [unionLeft]
      simpa [hu] using hm
    obtain ⟨S, hSmem, hSmax⟩ := Finset.exists_max_image smallSets Finset.card ⟨∅, hempty_mem⟩
    obtain ⟨hSpow, hSlt⟩ := Finset.mem_filter.mp hSmem
    have hSsub : S ⊆ allComps := Finset.mem_powerset.mp hSpow
    have hall_eq : unionLeft allComps = X := by
      ext x
      simp only [unionLeft, Finset.mem_filter, Finset.mem_univ, true_and, allComps,
        Finset.mem_image]
      exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, ⟨Sum.inl ⟨x, hx⟩, rfl⟩⟩⟩
    have hne_all : S ≠ allComps := by
      intro heq
      have hcard_eq : (unionLeft S).card = X.card := by rw [heq, hall_eq]
      have hlt' : (X.card : ℝ) < m := hcard_eq ▸ hSlt
      linarith
    have hdiff_ne : (allComps \ S).Nonempty :=
      Finset.nonempty_of_ne_empty (fun h ↦ hne_all (Finset.Subset.antisymm hSsub
        (Finset.sdiff_eq_empty_iff_subset.mp h)))
    obtain ⟨D, hD⟩ := hdiff_ne
    obtain ⟨hDall, hDns⟩ := Finset.mem_sdiff.mp hD
    let S' : Finset H.ConnectedComponent := insert D S
    have hS'sub : S' ⊆ allComps := Finset.insert_subset_iff.mpr ⟨hDall, hSsub⟩
    have hS'ge : m ≤ ((unionLeft S').card : ℝ) := by
      by_contra! hS'lt
      have hS'mem : S' ∈ smallSets :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'sub, hS'lt⟩
      have hle := hSmax S' hS'mem
      have hcard_lt : S.card < S'.card := by
        rw [Finset.card_insert_of_notMem hDns]
        omega
      omega
    have hunion_eq : unionLeft S' = unionLeft S ∪ compLeft D := by
      ext x
      simp only [unionLeft, compLeft, S', Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, exists_or]
      tauto
    have hS'le : ((unionLeft S').card : ℝ) < 2 * m := by
      have hcard_le : (unionLeft S').card ≤ (unionLeft S).card + (compLeft D).card := by
        rw [hunion_eq]
        exact Finset.card_union_le _ _
      have hcast : ((unionLeft S').card : ℝ) ≤
          ((unionLeft S).card : ℝ) + ((compLeft D).card : ℝ) := by
        exact_mod_cast hcard_le
      linarith [(hbig D).1]
    have hYdiff : ((Y \ unionRight S').card : ℝ) < m := hsdiff_lt_of_LR S' hS'ge
    have hSR : m ≤ ((unionRight S').card : ℝ) := by
      have hsub_card : (unionRight S').card + (Y \ unionRight S').card = Y.card := by
        have hs : (Y \ unionRight S').card = Y.card - (unionRight S' ∩ Y).card :=
          Finset.card_sdiff
        rw [Finset.inter_eq_left.mpr (hunionRight_sub S')] at hs
        have hl := Finset.card_le_card (hunionRight_sub S')
        omega
      have hcast : ((unionRight S').card : ℝ) + ((Y \ unionRight S').card : ℝ) = (Y.card : ℝ) := by
        exact_mod_cast hsub_card
      linarith
    have hXdiff : m ≤ ((X \ unionLeft S').card : ℝ) := by
      have hsub_card : (unionLeft S').card + (X \ unionLeft S').card = X.card := by
        have hs : (X \ unionLeft S').card = X.card - (unionLeft S' ∩ X).card :=
          Finset.card_sdiff
        rw [Finset.inter_eq_left.mpr (hunionLeft_sub S')] at hs
        have hl := Finset.card_le_card (hunionLeft_sub S')
        omega
      have hcast : ((unionLeft S').card : ℝ) + ((X \ unionLeft S').card : ℝ) = (X.card : ℝ) := by
        exact_mod_cast hsub_card
      linarith
    have hXdiff_lt : ((X \ unionLeft S').card : ℝ) < m := hsdiff_lt_of_RL S' hSR
    linarith

/-- **Large connected component in every dense pair**: for any constant `c₀ > 0`, if
`(p n) / sqrt (log n / n) → ∞`, then with high probability every pair `X, Y ⊆ Fin n` with
`|X|, |Y| ≥ 100 * c₀ * sqrt (n * log n)` induces a bipartite subgraph containing a connected
component missing at most `c₀ * sqrt (n * log n)` vertices. -/
theorem big_component {c₀ : ℝ} (hc₀ : 0 < c₀) {p : ℕ → unitInterval}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) / Real.sqrt (Real.log n / n))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ ↦ (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real
        {G : SimpleGraph (Fin n ⊕ Fin n) |
          ∀ X Y : Finset (Fin n),
            100 * c₀ * Real.sqrt (n * Real.log n) ≤ (X.card : ℝ) →
            100 * c₀ * Real.sqrt (n * Real.log n) ≤ (Y.card : ℝ) →
            ∃ C : (inducedBipartiteGraph G X Y).ConnectedComponent,
              ((C.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) ≤ c₀ * Real.sqrt (n * Real.log n)})
      Filter.atTop (nhds 1) := by
  classical
  have hc_half : 0 < c₀ / 2 := by positivity
  have hcross := no_large_crossings (c := c₀ / 2) hc_half hp
  let CrossGood : (n : ℕ) → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n ⊕ Fin n) |
      ∀ X' Y' : Finset (Fin n),
        (c₀ / 2) * Real.sqrt (n * Real.log n) ≤ (X'.card : ℝ) →
        (c₀ / 2) * Real.sqrt (n * Real.log n) ≤ (Y'.card : ℝ) →
        1 ≤ crossEdgeCount G X' Y'}
  let CompGood : (n : ℕ) → Set (SimpleGraph (Fin n ⊕ Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n ⊕ Fin n) |
      ∀ X Y : Finset (Fin n),
        100 * c₀ * Real.sqrt (n * Real.log n) ≤ (X.card : ℝ) →
        100 * c₀ * Real.sqrt (n * Real.log n) ≤ (Y.card : ℝ) →
        ∃ C : (inducedBipartiteGraph G X Y).ConnectedComponent,
          ((C.suppᶜ : Set (X ⊕ Y)).ncard : ℝ) ≤ c₀ * Real.sqrt (n * Real.log n)}
  have hle : ∀ᶠ n : ℕ in atTop,
      (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real (CrossGood n) ≤
        (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real (CompGood n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hn_pos : (0 : ℝ) < n := by positivity
    let m : ℝ := (c₀ / 2) * Real.sqrt (n * Real.log n)
    have hm : 0 < m := mul_pos hc_half (Real.sqrt_pos.mpr (mul_pos hn_pos hlog_pos))
    have hsub : CrossGood n ⊆ CompGood n := by
      intro G hG X Y hX hY
      have hX' : 200 * m ≤ (X.card : ℝ) := by
        have hEq : 200 * m = 100 * c₀ * Real.sqrt (n * Real.log n) := by dsimp [m]; ring
        linarith
      have hY' : 200 * m ≤ (Y.card : ℝ) := by
        have hEq : 200 * m = 100 * c₀ * Real.sqrt (n * Real.log n) := by dsimp [m]; ring
        linarith
      obtain ⟨C, hC⟩ := exists_big_component_of_no_large_crossings G hm hG X Y hX' hY'
      have h2m : 2 * m = c₀ * Real.sqrt (n * Real.log n) := by dsimp [m]; ring
      exact ⟨C, h2m ▸ hC⟩
    have : Finite (SimpleGraph (Fin n ⊕ Fin n)) := finite_simpleGraph_fin_sum n
    exact measureReal_mono hsub
  have hle1 : ∀ᶠ n : ℕ in atTop,
      (SimpleGraph.bipartiteRandom (Fin n) (Fin n) (p n)).real (CompGood n) ≤ 1 := by
    refine Eventually.of_forall fun n ↦ ?_
    exact measureReal_le_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hcross tendsto_const_nhds hle hle1

end BigComponent

end Papers.arxiv_2609_17567
