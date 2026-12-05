module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinfeng Zhu, "Paths maximize the expected
   range of graph-indexed random walks", arXiv:2609.19728, https://arxiv.org/abs/2609.19728.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19728.HeightFunctions
public import Papers.arxiv_2609_19728.GraphContraction

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

/-!
# Conditioning on Full Zero Sets, Bipartite Decimation, and Reflection Bounds

This module formalizes Section 2 (`\label{sec:decimation}`) of Yinfeng Zhu,
"Paths maximize the expected range of graph-indexed random walks" (`arXiv:2609.19728`):

1. **Conditioning on the full zero set (`\label{lem:fullzero}`, `\label{eq:quotient-average}`)**:
   For any connected graph `S` and any realizable full zero set `A` of a rooted lazy height
   function on `S`, the simple quotient `quotientGraph S A` is bipartite, `descentLazyEquiv`
   bijects the `A`-fiber of `lazyHeights S o` onto `standardHeights (quotientGraph S A) [o]`
   preserving `heightRange`, and expectations of `heightRange` under full-zero-set-weighted
   lazy laws reduce to expectations of `expectedStandardRange (quotientGraph S A)`.
2. **Bipartite decimation and single-class marginals (`\label{lem:marginal}`,
   `\label{eq:marginal}`)**:
   For a connected bipartite graph `G` on at least two vertices with bipartition `(B, W)`, the
   auxiliary graphs `auxGraph G B` and `auxGraph G W` are connected on strictly fewer vertices,
   `decimateHeight B b₀ f` maps `standardHeights G o` surjectively onto
   `lazyHeights (auxGraph G B) b₀`, and each fiber has cardinality `2 ^ constNeighborCount G W g`.
3. **Range decomposition (`\label{prop:decimation}`, `\label{eq:range-decomposition}`,
   `\label{eq:decimation}`)**:
   Pointwise `heightRange f = 1 + heightRange (decimateHeight B b₀ f) +
   heightRange (decimateHeight W w₀ f)`, yielding
   `expectedStandardRange G = 1 + decimatedQuotientExpectedRange G B W b₀ +
   decimatedQuotientExpectedRange G W B w₀` with strictly smaller quotient graphs.
4. **Common-neighbour reflection and forest bound (`\label{lem:reflection}`,
   `\label{eq:reflection}`, `\label{eq:bhm-forest}`)**:
   Component sign-reflection across `{|f| > 0}` shows `|standardHeights G o| ≤ 2 * |{f u = f v}|`
   for distinct vertices `u, v` sharing a common neighbor `w`, and edge contraction along a forest
   `F` in `auxGraph G B` yields `|standardHeights G o| ≤ 2 ^ F.card * |{F ⊆ A_{g_B}}|`.

## Main declarations

- `Papers.«arxiv-2609.19728».quotientGraph_isBipartite_of_zeroEdgeSet`,
  `Papers.«arxiv-2609.19728».descentLazyEquiv`,
  `Papers.«arxiv-2609.19728».weightedLazyRange_eq_quotient_expectation`,
  `Papers.«arxiv-2609.19728».weightedLazyPMF`,
  `Papers.«arxiv-2609.19728».pmf_zeroEdgeSet_expectation`.
- `Papers.«arxiv-2609.19728».auxGraph`, `Papers.«arxiv-2609.19728».auxGraph_connected`,
  `Papers.«arxiv-2609.19728».decimateHeight`, `Papers.«arxiv-2609.19728».constNeighborCount`,
  `Papers.«arxiv-2609.19728».auxZeroSetWeight`,
  `Papers.«arxiv-2609.19728».card_decimateHeight_fiber`,
  `Papers.«arxiv-2609.19728».decimateHeight_surjective`,
  `Papers.«arxiv-2609.19728».marginal_decimateHeight_eq`.
- `Papers.«arxiv-2609.19728».heightRange_eq_one_add_decimateHeight`,
  `Papers.«arxiv-2609.19728».decimatedQuotientExpectedRange`,
  `Papers.«arxiv-2609.19728».expectedStandardRange_eq_one_add_decimation`,
  `Papers.«arxiv-2609.19728».card_quotientGraph_auxGraph_lt`.
- `Papers.«arxiv-2609.19728».two_mul_card_eq_on_common_neighbor`,
  `Papers.«arxiv-2609.19728».pow_two_mul_card_forest_subset_zeroEdgeSet`.

## Source correspondence

- `main.tex`, Section 2 (`\label{sec:decimation}`):
  Lemmas `\label{lem:fullzero}`, `\label{lem:marginal}`, Proposition `\label{prop:decimation}`,
  and Lemma `\label{lem:reflection}`.

-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2609_19728

open Finset SimpleGraph

/-- Finiteness of connected components of `edgeSubgraph A` on a finite vertex type. -/
noncomputable instance instFintypeConnectedComponentEdgeSubgraph
    {V : Type*} [Finite V] (A : Finset (Sym2 V)) :
    Fintype (edgeSubgraph A).ConnectedComponent :=
  Fintype.ofFinite _

/-- Decidable equality on connected components of `edgeSubgraph A`. -/
noncomputable instance instDecidableEqConnectedComponentEdgeSubgraph
    {V : Type*} (A : Finset (Sym2 V)) :
    DecidableEq (edgeSubgraph A).ConnectedComponent :=
  Classical.decEq _

/-! ### Part A: Conditioning on the Full Zero Set -/

section FullZeroSet

private lemma heightRange_comp_surjective {V W : Type*} [Fintype V] [Nonempty V]
    [Fintype W] [Nonempty W] (f : W → ℤ) {π : V → W} (hπ : Function.Surjective π) :
    heightRange (f ∘ π) = heightRange f := by
  refine le_antisymm ((heightRange_le_iff _ _).mpr fun u v ↦ ?_)
    ((heightRange_le_iff _ _).mpr fun x y ↦ ?_)
  · exact sub_le_heightRange f (π u) (π v)
  · obtain ⟨u, rfl⟩ := hπ x
    obtain ⟨v, rfl⟩ := hπ y
    exact sub_le_heightRange (f ∘ π) u v

private lemma card_eq_of_subtype_equiv {α β : Type*} {s : Finset α} {t : Finset β}
    (e : {x // x ∈ s} ≃ {y // y ∈ t}) : s.card = t.card :=
  Finset.card_bij (fun x hx ↦ (e ⟨x, hx⟩).1) (fun x hx ↦ (e ⟨x, hx⟩).2)
    (fun _ _ _ _ h ↦ Subtype.ext_iff.mp (e.injective (Subtype.ext h)))
    (fun y hy ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2,
      Subtype.ext_iff.mp (e.apply_symm_apply ⟨y, hy⟩)⟩)

/-- Descending a lazy height function `g` onto `quotientGraph S (zeroEdgeSet S g)` yields a
standard height function rooted at the component of `o`. -/
theorem isStandardHeight_quotient_of_zeroEdgeSet {V : Type*} [Fintype V]
    {S : SimpleGraph V} {o : V} {g : V → ℤ} (hg : isLazyHeight S o g) :
    isStandardHeight (quotientGraph S (zeroEdgeSet S g))
      ((edgeSubgraph (zeroEdgeSet S g)).connectedComponentMk o)
      (SimpleGraph.ConnectedComponent.lift g fun _ _ p hp ↦ by
        clear hp
        induction p with
        | nil => rfl
        | @cons a b c hab _ ih =>
          rw [edgeSubgraph_adj, mk_mem_zeroEdgeSet_iff] at hab
          exact hab.1.2.trans ih) := by
  refine ⟨hg.1, fun C₁ C₂ hC ↦ ?_⟩
  obtain ⟨hne, u, v, rfl, rfl, huv⟩ := (quotientGraph_adj S (zeroEdgeSet S g) C₁ C₂).mp hC
  change |g u - g v| = 1
  have hne_val : g u ≠ g v := fun h ↦ hne (SimpleGraph.ConnectedComponent.sound
    ((edgeSubgraph_adj (zeroEdgeSet S g) u v).mpr
      ⟨mk_mem_zeroEdgeSet_iff.mpr ⟨huv, h⟩, fun h' ↦ hne (congrArg _ h')⟩).reachable)
  rcases abs_le.mp (hg.2 huv) with ⟨h1, h2⟩
  rcases (by omega : g u - g v = 1 ∨ g u - g v = -1) with h | h <;> simp [h]

/-- If `A` is the full zero set of a rooted lazy height function on a connected graph `S`, then
the simple quotient graph `quotientGraph S A` is bipartite. -/
theorem quotientGraph_isBipartite_of_zeroEdgeSet {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} (hS : S.Connected) {o : V} {A : Finset (Sym2 V)}
    (hfull : ∃ g₀ : V → ℤ, g₀ ∈ lazyHeights S o ∧ zeroEdgeSet S g₀ = A) :
    (quotientGraph S A).IsBipartite := by
  obtain ⟨g₀, hg₀, rfl⟩ := hfull
  exact (isStandardHeight_quotient_of_zeroEdgeSet ((mem_lazyHeights_iff hS).mp hg₀)).isBipartite

/-- Range-preserving bijection between lazy height functions on `S` having full zero set `A`
and standard height functions on `quotientGraph S A`. -/
noncomputable def descentLazyEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} (hS : S.Connected) (o : V) {A : Finset (Sym2 V)}
    (hfull : ∃ g₀ : V → ℤ, g₀ ∈ lazyHeights S o ∧ zeroEdgeSet S g₀ = A) :
    {g : V → ℤ // g ∈ lazyHeights S o ∧ zeroEdgeSet S g = A} ≃
      {h : (edgeSubgraph A).ConnectedComponent → ℤ //
        h ∈ standardHeights (quotientGraph S A) ((edgeSubgraph A).connectedComponentMk o)} where
  toFun g := ⟨SimpleGraph.ConnectedComponent.lift g.1 (fun _ _ p hp ↦ by
    clear hp
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      rw [edgeSubgraph_adj, ← g.2.2, mk_mem_zeroEdgeSet_iff] at hab
      exact hab.1.2.trans ih), by
    obtain ⟨g, hg, rfl⟩ := g
    rw [mem_standardHeights_iff (quotientGraph_connected hS _)]
    exact isStandardHeight_quotient_of_zeroEdgeSet ((mem_lazyHeights_iff hS).mp hg)⟩
  invFun h := ⟨fun v ↦ h.1 ((edgeSubgraph A).connectedComponentMk v), by
    obtain ⟨g₀, hg₀, hA₀⟩ := hfull
    have hh : isStandardHeight (quotientGraph S A)
        ((edgeSubgraph A).connectedComponentMk o) h.1 :=
      (mem_standardHeights_iff (quotientGraph_connected hS A)).mp h.2
    have hlazy : isLazyHeight S o (fun v ↦ h.1 ((edgeSubgraph A).connectedComponentMk v)) := by
      refine ⟨hh.1, fun u v huv ↦ ?_⟩
      by_cases hmk : (edgeSubgraph A).connectedComponentMk u =
          (edgeSubgraph A).connectedComponentMk v
      · simp [hmk]
      · exact le_of_eq (hh.2 ((quotientGraph_adj S A _ _).mpr ⟨hmk, u, v, rfl, rfl, huv⟩))
    refine ⟨(mem_lazyHeights_iff hS).mpr hlazy, ?_⟩
    ext e; induction e using Sym2.inductionOn with | _ u v =>
    rw [mk_mem_zeroEdgeSet_iff]
    constructor
    · rintro ⟨huv, heq⟩
      have hmk : (edgeSubgraph A).connectedComponentMk u =
          (edgeSubgraph A).connectedComponentMk v := by
        by_contra hne
        have hadj := hh.2 ((quotientGraph_adj S A _ _).mpr ⟨hne, u, v, rfl, rfl, huv⟩)
        rw [heq, sub_self, abs_zero] at hadj; omega
      have hreach_eq : ∀ {x y : V}, (edgeSubgraph A).Reachable x y → g₀ x = g₀ y := by
        rintro x y ⟨p⟩; clear hmk huv
        induction p with
        | nil => rfl
        | @cons a b c hab _ ih =>
          rw [edgeSubgraph_adj, ← hA₀, mk_mem_zeroEdgeSet_iff] at hab
          exact hab.1.2.trans ih
      exact hA₀ ▸ mk_mem_zeroEdgeSet_iff.mpr
        ⟨huv, hreach_eq (SimpleGraph.ConnectedComponent.exact hmk)⟩
    · intro heA
      have he₀ := mk_mem_zeroEdgeSet_iff.mp (hA₀ ▸ heA)
      exact ⟨he₀.1, congrArg h.1 (SimpleGraph.ConnectedComponent.sound
        ((edgeSubgraph_adj A u v).mpr ⟨heA, he₀.1.ne⟩).reachable)⟩⟩
  left_inv g := by ext v; rfl
  right_inv h := by ext C; induction C using SimpleGraph.ConnectedComponent.ind with | _ v => rfl

/-- Pointwise evaluation rule for `descentLazyEquiv`. -/
@[simp]
theorem descentLazyEquiv_apply {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} (hS : S.Connected) (o : V) {A : Finset (Sym2 V)}
    (hfull : ∃ g₀ : V → ℤ, g₀ ∈ lazyHeights S o ∧ zeroEdgeSet S g₀ = A)
    (g : {g : V → ℤ // g ∈ lazyHeights S o ∧ zeroEdgeSet S g = A}) (v : V) :
    (descentLazyEquiv hS o hfull g).1 ((edgeSubgraph A).connectedComponentMk v) = g.1 v :=
  rfl

/-- Inverse evaluation rule for `descentLazyEquiv`. -/
@[simp]
theorem descentLazyEquiv_symm_apply {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} (hS : S.Connected) (o : V) {A : Finset (Sym2 V)}
    (hfull : ∃ g₀ : V → ℤ, g₀ ∈ lazyHeights S o ∧ zeroEdgeSet S g₀ = A)
    (h : {h : (edgeSubgraph A).ConnectedComponent → ℤ //
      h ∈ standardHeights (quotientGraph S A) ((edgeSubgraph A).connectedComponentMk o)})
    (v : V) :
    ((descentLazyEquiv hS o hfull).symm h).1 v =
      h.1 ((edgeSubgraph A).connectedComponentMk v) :=
  rfl

/-- `descentLazyEquiv` preserves `heightRange`. -/
theorem heightRange_descentLazyEquiv {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {S : SimpleGraph V} (hS : S.Connected) (o : V) {A : Finset (Sym2 V)}
    (hfull : ∃ g₀ : V → ℤ, g₀ ∈ lazyHeights S o ∧ zeroEdgeSet S g₀ = A)
    (g : {g : V → ℤ // g ∈ lazyHeights S o ∧ zeroEdgeSet S g = A}) :
    heightRange (descentLazyEquiv hS o hfull g).1 = heightRange g.1 := by
  have : Nonempty (edgeSubgraph A).ConnectedComponent :=
    ⟨(edgeSubgraph A).connectedComponentMk o⟩
  exact (heightRange_comp_surjective (descentLazyEquiv hS o hfull g).1
    (fun C ↦ C.exists_rep)).symm

/-- Conditional uniformity on a full zero set `A`: the sum of `heightRange g` over the `A`-fiber
in `lazyHeights S o` equals the fiber cardinality times `expectedStandardRange (quotientGraph S A)`.
-/
theorem sum_filter_zeroEdgeSet_heightRange {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {S : SimpleGraph V} (hS : S.Connected) (o : V) (A : Finset (Sym2 V)) :
    (∑ g ∈ (lazyHeights S o).filter (fun g ↦ zeroEdgeSet S g = A), (heightRange g : ℝ)) =
      ((lazyHeights S o).filter (fun g ↦ zeroEdgeSet S g = A)).card *
        expectedStandardRange (quotientGraph S A) := by
  classical
  set F := (lazyHeights S o).filter (fun g ↦ zeroEdgeSet S g = A)
  by_cases hne : F.Nonempty
  · obtain ⟨g₀, hg₀⟩ := hne
    rw [Finset.mem_filter] at hg₀
    let e := descentLazyEquiv hS o ⟨g₀, hg₀⟩
    let _ : Nonempty (edgeSubgraph A).ConnectedComponent :=
      ⟨(edgeSubgraph A).connectedComponentMk o⟩
    have hcard : F.card =
        (standardHeights (quotientGraph S A) ((edgeSubgraph A).connectedComponentMk o)).card :=
      Finset.card_bij (fun g hg ↦ (e ⟨g, Finset.mem_filter.mp hg⟩).1)
        (fun g hg ↦ (e ⟨g, Finset.mem_filter.mp hg⟩).2)
        (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
        (fun h hh ↦ ⟨(e.symm ⟨h, hh⟩).1, Finset.mem_filter.mpr (e.symm ⟨h, hh⟩).2,
          congrArg Subtype.val (e.apply_symm_apply ⟨h, hh⟩)⟩)
    have hsum : (∑ g ∈ F, (heightRange g : ℝ)) =
        ∑ h ∈ standardHeights (quotientGraph S A) ((edgeSubgraph A).connectedComponentMk o),
          (heightRange h : ℝ) :=
      Finset.sum_bij (fun g hg ↦ (e ⟨g, Finset.mem_filter.mp hg⟩).1)
        (fun g hg ↦ (e ⟨g, Finset.mem_filter.mp hg⟩).2)
        (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
        (fun h hh ↦ ⟨(e.symm ⟨h, hh⟩).1, Finset.mem_filter.mpr (e.symm ⟨h, hh⟩).2,
          congrArg Subtype.val (e.apply_symm_apply ⟨h, hh⟩)⟩)
        (fun g hg ↦ congrArg Nat.cast
          (heightRange_descentLazyEquiv hS o ⟨g₀, hg₀⟩ ⟨g, Finset.mem_filter.mp hg⟩).symm)
    rw [hsum, expectedStandardRange_eq (quotientGraph_connected hS A)
      ((edgeSubgraph A).connectedComponentMk o), hcard, ← mul_assoc]
    have hpos : ((standardHeights (quotientGraph S A)
        ((edgeSubgraph A).connectedComponentMk o)).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((standardHeights_nonempty_iff (quotientGraph_connected hS A) _).mpr
        (quotientGraph_isBipartite_of_zeroEdgeSet hS ⟨g₀, hg₀⟩)).card_pos.ne'
    rw [mul_inv_cancel₀ hpos, one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Weighted sum identity over `lazyHeights S o` reducing `heightRange` to
`expectedStandardRange (quotientGraph S (zeroEdgeSet S g))`. -/
theorem sum_weighted_lazyRange_eq_quotient {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {S : SimpleGraph V} (hS : S.Connected) (o : V) (ω : Finset (Sym2 V) → ℝ) :
    (∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g) * (heightRange g : ℝ)) =
      ∑ g ∈ lazyHeights S o,
        ω (zeroEdgeSet S g) * expectedStandardRange (quotientGraph S (zeroEdgeSet S g)) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := lazyHeights S o)
      (t := (lazyHeights S o).image (zeroEdgeSet S)) (g := zeroEdgeSet S)
      (fun g hg ↦ Finset.mem_image_of_mem _ hg),
    ← Finset.sum_fiberwise_of_maps_to (s := lazyHeights S o)
      (t := (lazyHeights S o).image (zeroEdgeSet S)) (g := zeroEdgeSet S)
      (fun g hg ↦ Finset.mem_image_of_mem _ hg)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hL : (∑ g ∈ (lazyHeights S o).filter (fun g ↦ zeroEdgeSet S g = A),
      ω (zeroEdgeSet S g) * (heightRange g : ℝ)) =
      ω A * ∑ g ∈ (lazyHeights S o).filter (fun g ↦ zeroEdgeSet S g = A),
        (heightRange g : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
  have hR : (∑ g ∈ (lazyHeights S o).filter (fun g ↦ zeroEdgeSet S g = A),
      ω (zeroEdgeSet S g) * expectedStandardRange (quotientGraph S (zeroEdgeSet S g))) =
      ω A * (((lazyHeights S o).filter (fun g ↦ zeroEdgeSet S g = A)).card : ℝ) *
        expectedStandardRange (quotientGraph S A) := by
    have hcongr : (∑ g ∈ (lazyHeights S o).filter (fun g ↦ zeroEdgeSet S g = A),
        ω (zeroEdgeSet S g) * expectedStandardRange (quotientGraph S (zeroEdgeSet S g))) =
        ∑ _g ∈ (lazyHeights S o).filter (fun g ↦ zeroEdgeSet S g = A),
          ω A * expectedStandardRange (quotientGraph S A) :=
      Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hL, hR, sum_filter_zeroEdgeSet_heightRange hS o A]
  ring

/-- Quotient-expectation identity for any non-negative weight function `ω` on full zero sets with
positive total partition sum. -/
theorem weightedLazyRange_eq_quotient_expectation {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {S : SimpleGraph V} (hS : S.Connected) (o : V)
    (ω : Finset (Sym2 V) → ℝ) :
    (∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g))⁻¹ *
        ∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g) * (heightRange g : ℝ) =
      (∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g))⁻¹ *
        ∑ g ∈ lazyHeights S o,
          ω (zeroEdgeSet S g) * expectedStandardRange (quotientGraph S (zeroEdgeSet S g)) := by
  rw [sum_weighted_lazyRange_eq_quotient hS o ω]

/-- The probability mass function on `lazyHeights S o` proportional to `ω (zeroEdgeSet S g)`. -/
noncomputable def weightedLazyPMF {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} (o : V) (ω : Finset (Sym2 V) → ℝ)
    (hω : ∀ A, 0 ≤ ω A) (hZ : 0 < ∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g)) :
    PMF (V → ℤ) := by
  classical
  let Z := ∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g)
  refine PMF.ofFinset
    (fun g ↦ if g ∈ lazyHeights S o then ENNReal.ofReal (ω (zeroEdgeSet S g) / Z) else 0)
    (lazyHeights S o) ?_ (fun _ hg ↦ ite_eq_right hg)
  rw [Finset.sum_congr rfl (fun g hg ↦ ite_eq_left hg)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ ↦ div_nonneg (hω _) hZ.le)]
  rw [← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- Definitional equation for `weightedLazyPMF`. -/
theorem weightedLazyPMF_def {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} (o : V) (ω : Finset (Sym2 V) → ℝ)
    (hω : ∀ A, 0 ≤ ω A) (hZ : 0 < ∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g)) :
    weightedLazyPMF o ω hω hZ = by
      classical
      let Z := ∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g)
      exact PMF.ofFinset
        (fun g ↦ if g ∈ lazyHeights S o then ENNReal.ofReal (ω (zeroEdgeSet S g) / Z) else 0)
        (lazyHeights S o) (by
          rw [Finset.sum_congr rfl (fun g hg ↦ ite_eq_left hg),
            ← ENNReal.ofReal_sum_of_nonneg (fun g _ ↦ div_nonneg (hω _) hZ.le),
            ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one])
        (fun _ hg ↦ ite_eq_right hg) :=
  rfl

/-- Pointwise evaluation of `weightedLazyPMF`. -/
@[simp]
theorem weightedLazyPMF_apply {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} (o : V) (ω : Finset (Sym2 V) → ℝ)
    (hω : ∀ A, 0 ≤ ω A) (hZ : 0 < ∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g))
    (g : V → ℤ) :
    weightedLazyPMF o ω hω hZ g =
      if g ∈ lazyHeights S o then
        ENNReal.ofReal (ω (zeroEdgeSet S g) / ∑ g' ∈ lazyHeights S o, ω (zeroEdgeSet S g'))
      else 0 := by
  classical
  rfl

/-- Support of `weightedLazyPMF` is contained in `lazyHeights S o`. -/
theorem support_weightedLazyPMF_subset {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} (o : V) (ω : Finset (Sym2 V) → ℝ)
    (hω : ∀ A, 0 ≤ ω A) (hZ : 0 < ∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g)) :
    (weightedLazyPMF o ω hω hZ).support ⊆ (lazyHeights S o : Set (V → ℤ)) := by
  intro g hg
  rw [PMF.mem_support_iff, weightedLazyPMF_apply] at hg
  by_contra hmem
  exact hg (ite_eq_right hmem)

/-- Integration against `weightedLazyPMF` computes the normalized `ω`-weighted sum over
`lazyHeights S o`. -/
theorem integral_weightedLazyPMF {V : Type*} [Fintype V] [DecidableEq V]
    {S : SimpleGraph V} (o : V) (ω : Finset (Sym2 V) → ℝ)
    (hω : ∀ A, 0 ≤ ω A) (hZ : 0 < ∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g))
    (F : (V → ℤ) → ℝ) :
    ∫ g, F g ∂(weightedLazyPMF o ω hω hZ).toMeasure =
      (∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g))⁻¹ *
        ∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g) * F g := by
  classical
  let p := weightedLazyPMF o ω hω hZ
  have hint : MeasureTheory.Integrable F p.toMeasure := by
    have hon : MeasureTheory.IntegrableOn F p.support p.toMeasure :=
      MeasureTheory.IntegrableOn.of_finite
        ((lazyHeights S o).finite_toSet.subset (support_weightedLazyPMF_subset o ω hω hZ))
    rwa [MeasureTheory.IntegrableOn, p.restrict_toMeasure_support] at hon
  rw [PMF.integral_eq_tsum p F hint,
    tsum_eq_sum (s := lazyHeights S o) (fun g hg ↦ by simp [p, hg]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  rw [weightedLazyPMF_apply, ite_eq_left hg,
    ENNReal.toReal_ofReal (div_nonneg (hω _) hZ.le), smul_eq_mul]
  ring

/-- General PMF form of the quotient-expectation identity: for any `PMF (V → ℤ)` supported on
`lazyHeights S o` whose probabilities are proportional to `ω (zeroEdgeSet S g)`, the expectation
of `heightRange g` equals that of `expectedStandardRange (quotientGraph S (zeroEdgeSet S g))`.
-/
theorem pmf_zeroEdgeSet_expectation {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {S : SimpleGraph V} (hS : S.Connected) (o : V) (μ : PMF (V → ℤ))
    (hsupp : μ.support ⊆ (lazyHeights S o : Set (V → ℤ)))
    (ω : Finset (Sym2 V) → ℝ) (c : ℝ)
    (hprop : ∀ g ∈ lazyHeights S o, (μ g).toReal = c * ω (zeroEdgeSet S g)) :
    (∫ g, (heightRange g : ℝ) ∂μ.toMeasure) =
      ∫ g, expectedStandardRange (quotientGraph S (zeroEdgeSet S g)) ∂μ.toMeasure := by
  have hint : ∀ F : (V → ℤ) → ℝ, MeasureTheory.Integrable F μ.toMeasure := fun F ↦ by
    have hon : MeasureTheory.IntegrableOn F μ.support μ.toMeasure :=
      MeasureTheory.IntegrableOn.of_finite ((lazyHeights S o).finite_toSet.subset hsupp)
    rwa [MeasureTheory.IntegrableOn, μ.restrict_toMeasure_support] at hon
  have hzero : ∀ (F : (V → ℤ) → ℝ) (g : V → ℤ),
      g ∉ lazyHeights S o → (μ g).toReal • F g = 0 := fun F g hg ↦ by
    have hnot : g ∉ μ.support := fun h ↦ hg (hsupp h)
    rw [PMF.mem_support_iff, not_not] at hnot
    simp [hnot]
  rw [PMF.integral_eq_tsum μ _ (hint _), PMF.integral_eq_tsum μ _ (hint _),
    tsum_eq_sum (s := lazyHeights S o) (fun g hg ↦ hzero (fun x ↦ (heightRange x : ℝ)) g hg),
    tsum_eq_sum (s := lazyHeights S o)
      (fun g hg ↦ hzero (fun x ↦ expectedStandardRange (quotientGraph S (zeroEdgeSet S x))) g hg)]
  have hL : (∑ g ∈ lazyHeights S o, (μ g).toReal • (heightRange g : ℝ)) =
      c * ∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g) * (heightRange g : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g hg ↦ by rw [smul_eq_mul, hprop g hg, mul_assoc]
  have hR : (∑ g ∈ lazyHeights S o,
        (μ g).toReal • expectedStandardRange (quotientGraph S (zeroEdgeSet S g))) =
      c * ∑ g ∈ lazyHeights S o,
        ω (zeroEdgeSet S g) * expectedStandardRange (quotientGraph S (zeroEdgeSet S g)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g hg ↦ by rw [smul_eq_mul, hprop g hg, mul_assoc]
  rw [hL, hR, sum_weighted_lazyRange_eq_quotient hS o ω]

/-- Expectation of `heightRange` under `weightedLazyPMF` equals the expectation of
`expectedStandardRange (quotientGraph S (zeroEdgeSet S g))`. -/
theorem integral_weightedLazyPMF_heightRange {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {S : SimpleGraph V} (hS : S.Connected) (o : V)
    (ω : Finset (Sym2 V) → ℝ) (hω : ∀ A, 0 ≤ ω A)
    (hZ : 0 < ∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g)) :
    (∫ g, (heightRange g : ℝ) ∂(weightedLazyPMF o ω hω hZ).toMeasure) =
      ∫ g, expectedStandardRange (quotientGraph S (zeroEdgeSet S g))
        ∂(weightedLazyPMF o ω hω hZ).toMeasure := by
  refine pmf_zeroEdgeSet_expectation hS o (weightedLazyPMF o ω hω hZ)
    (support_weightedLazyPMF_subset o ω hω hZ) ω
    (∑ g ∈ lazyHeights S o, ω (zeroEdgeSet S g))⁻¹ fun g hg ↦ ?_
  rw [weightedLazyPMF_apply, ite_eq_left hg,
    ENNReal.toReal_ofReal (div_nonneg (hω _) hZ.le), div_eq_inv_mul]

end FullZeroSet

/-! ### Part B: Auxiliary Graphs and Single-Class Marginal -/

section DecimationMarginal

/-- In a connected bipartite graph with at least two vertices, every vertex lies in `B` or `W`. -/
theorem mem_left_or_right_of_isBipartiteWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} (hBW : G.IsBipartiteWith B W)
    (hcard : 2 ≤ Fintype.card V) (v : V) : v ∈ B ∨ v ∈ W := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, huv⟩ := hG.preconnected.exists_adj_of_nontrivial v
  rcases hBW.mem_of_adj huv with ⟨hv, _⟩ | ⟨hv, _⟩
  exacts [Or.inl hv, Or.inr hv]

/-- In a connected bipartite graph with at least two vertices, the left bipartition class `B` is
nonempty. -/
theorem nonempty_left_of_isBipartiteWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} (hBW : G.IsBipartiteWith B W)
    (hcard : 2 ≤ Fintype.card V) : Nonempty B := by
  obtain ⟨v⟩ := hG.nonempty
  rcases mem_left_or_right_of_isBipartiteWith hG hBW hcard v with hv | hv
  · exact ⟨⟨v, hv⟩⟩
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, huv⟩ := hG.preconnected.exists_adj_of_nontrivial v
    exact ⟨⟨u, hBW.mem_of_mem_adj' hv huv.symm⟩⟩

/-- In a connected bipartite graph with at least two vertices, the right bipartition class `W` is
nonempty. -/
theorem nonempty_right_of_isBipartiteWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} (hBW : G.IsBipartiteWith B W)
    (hcard : 2 ≤ Fintype.card V) : Nonempty W :=
  nonempty_left_of_isBipartiteWith hG hBW.symm hcard

private lemma notMem_left_iff_mem_right {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} (hBW : G.IsBipartiteWith B W)
    (hcard : 2 ≤ Fintype.card V) (v : V) : v ∉ B ↔ v ∈ W :=
  ⟨fun hv ↦ (mem_left_or_right_of_isBipartiteWith hG hBW hcard v).resolve_left hv,
    fun hv ↦ Set.disjoint_right.mp hBW.disjoint hv⟩

private lemma exists_adj_left_of_right {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} (hBW : G.IsBipartiteWith B W)
    (hcard : 2 ≤ Fintype.card V) (w : W) : ∃ u : B, G.Adj u.1 w.1 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, huw⟩ := hG.preconnected.exists_adj_of_nontrivial w.1
  exact ⟨⟨u, hBW.mem_of_mem_adj' w.2 huw.symm⟩, huw.symm⟩

private lemma exists_adj_right_of_left {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} (hBW : G.IsBipartiteWith B W)
    (hcard : 2 ≤ Fintype.card V) (u : B) : ∃ w : W, G.Adj u.1 w.1 := by
  obtain ⟨w, huw⟩ := exists_adj_left_of_right hG hBW.symm hcard u
  exact ⟨w, huw.symm⟩

/-- The auxiliary graph `S_B` on vertex set `B`: two distinct vertices in `B` are adjacent if they
share a common neighbor outside `B` (equivalently, in `W`). -/
def auxGraph {V : Type*} (G : SimpleGraph V) (B : Set V) : SimpleGraph B where
  Adj u v := u ≠ v ∧ ∃ w : V, w ∉ B ∧ G.Adj u.1 w ∧ G.Adj v.1 w
  symm.symm _ _ := by rintro ⟨hne, w, hw, hu, hv⟩; exact ⟨hne.symm, w, hw, hv, hu⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional characterization of `auxGraph`. -/
theorem auxGraph_def {V : Type*} (G : SimpleGraph V) (B : Set V) :
    auxGraph G B =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ w : V, w ∉ B ∧ G.Adj u.1 w ∧ G.Adj v.1 w
        symm := ⟨fun _ _ ⟨hne, w, hw, hu, hv⟩ ↦ ⟨hne.symm, w, hw, hv, hu⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Characterization of adjacency in `auxGraph G B`. -/
@[simp]
theorem auxGraph_adj {V : Type*} (G : SimpleGraph V) (B : Set V) (u v : B) :
    (auxGraph G B).Adj u v ↔ u ≠ v ∧ ∃ w : V, w ∉ B ∧ G.Adj u.1 w ∧ G.Adj v.1 w :=
  Iff.rfl

/-- For a connected bipartite graph `G` on at least two vertices, `auxGraph G B` is connected. -/
theorem auxGraph_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} (hBW : G.IsBipartiteWith B W)
    (hcard : 2 ≤ Fintype.card V) : (auxGraph G B).Connected := by
  have : Nonempty B := nonempty_left_of_isBipartiteWith hG hBW hcard
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  obtain ⟨p⟩ := hG.preconnected u.1 v.1
  suffices ∀ (n : ℕ) {x y : V} (hx : x ∈ B) (hy : y ∈ B) (q : G.Walk x y),
      q.length ≤ n → (auxGraph G B).Reachable ⟨x, hx⟩ ⟨y, hy⟩ from
    this p.length u.2 v.2 p le_rfl
  intro n
  induction n with
  | zero =>
    intro x y hx hy q hlen
    cases q with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro x y hx hy q hlen
    cases q with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons _ w _ hxw q' =>
      have hwW : w ∈ W := hBW.mem_of_mem_adj hx hxw
      have hwB : w ∉ B := Set.disjoint_right.mp hBW.disjoint hwW
      cases q' with
      | nil => exact absurd hy hwB
      | @cons _ z _ hwz r =>
        have hzB : z ∈ B := hBW.mem_of_mem_adj' hwW hwz.symm
        have hxz : (auxGraph G B).Reachable ⟨x, hx⟩ ⟨z, hzB⟩ := by
          by_cases heq : (⟨x, hx⟩ : B) = ⟨z, hzB⟩
          · rw [heq]
          · exact ((auxGraph_adj G B ⟨x, hx⟩ ⟨z, hzB⟩).mpr
              ⟨heq, w, hwB, hxw, hwz.symm⟩).reachable
        have hrlen : r.length ≤ m := by simp at hlen; omega
        exact hxz.trans (ih hzB hy r hrlen)

/-- The bipartition class `B` has strictly fewer vertices than `V` when `G` is connected and
bipartite with at least two vertices. -/
theorem card_left_lt_of_isBipartiteWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} [Fintype B]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) :
    Fintype.card B < Fintype.card V := by
  classical
  obtain ⟨w, hw⟩ := nonempty_right_of_isBipartiteWith hG hBW hcard
  have hwB : w ∉ B := Set.disjoint_right.mp hBW.disjoint hw
  have hss : (Finset.univ.image (Subtype.val : B → V)) ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro huniv
    have hmem : w ∈ Finset.univ.image (Subtype.val : B → V) := huniv ▸ Finset.mem_univ w
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
    exact hwB (hu ▸ u.2)
  simpa [Finset.card_image_of_injective _ Subtype.val_injective] using Finset.card_lt_card hss

/-- The decimated height function `g_B(u) = (f(u) - f(b₀)) / 2` on bipartition class `B`. -/
def decimateHeight {V : Type*} (B : Set V) (b₀ : B) (f : V → ℤ) (u : B) : ℤ :=
  (f u.1 - f b₀.1) / 2

/-- Definitional equation for `decimateHeight`. -/
theorem decimateHeight_def {V : Type*} (B : Set V) (b₀ : B) (f : V → ℤ) (u : B) :
    decimateHeight B b₀ f u = (f u.1 - f b₀.1) / 2 :=
  rfl

/-- Subtracting a constant from `f` does not change `decimateHeight B b₀ f`. -/
@[simp]
theorem decimateHeight_sub_const {V : Type*} (B : Set V) (b₀ : B) (f : V → ℤ) (c : ℤ) :
    decimateHeight B b₀ (fun v ↦ f v - c) = decimateHeight B b₀ f := by
  ext u
  simp [decimateHeight_def, sub_sub_sub_cancel_right]

private lemma walk_parity_of_isBipartiteWith {V : Type*} {G : SimpleGraph V}
    {B W : Set V} (hBW : G.IsBipartiteWith B W) :
    ∀ {u v : V} (p : G.Walk u v),
      ((u ∈ B ∧ v ∈ B) ∨ (u ∈ W ∧ v ∈ W) → Even p.length) ∧
      ((u ∈ B ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ B) → Odd p.length) := by
  intro u v p
  induction p with
  | nil =>
    refine ⟨fun _ ↦ Even.zero, ?_⟩
    rintro (⟨hB, hW⟩ | ⟨hW, hB⟩) <;> exact absurd hW (Set.disjoint_left.mp hBW.disjoint hB)
  | @cons a b c hab q ih =>
    rw [Walk.length_cons, Nat.even_add_one, Nat.odd_add_one]
    refine ⟨?_, ?_⟩
    · rintro (⟨ha, hc⟩ | ⟨ha, hc⟩)
      · exact Nat.not_even_iff_odd.mpr (ih.2 (Or.inr ⟨hBW.mem_of_mem_adj ha hab, hc⟩))
      · exact Nat.not_even_iff_odd.mpr (ih.2 (Or.inl ⟨hBW.mem_of_mem_adj' ha hab.symm, hc⟩))
    · rintro (⟨ha, hc⟩ | ⟨ha, hc⟩)
      · exact Nat.not_odd_iff_even.mpr (ih.1 (Or.inr ⟨hBW.mem_of_mem_adj ha hab, hc⟩))
      · exact Nat.not_odd_iff_even.mpr (ih.1 (Or.inl ⟨hBW.mem_of_mem_adj' ha hab.symm, hc⟩))

private lemma even_sub_of_same_class {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {B W : Set V} (hBW : G.IsBipartiteWith B W) {f : V → ℤ}
    (hf : ∀ ⦃x y : V⦄, G.Adj x y → |f x - f y| = 1) (u v : B) :
    Even (f u.1 - f v.1) := by
  let f' : V → ℤ := fun x ↦ f x - f u.1
  have hf' : isStandardHeight G u.1 f' :=
    ⟨sub_self (f u.1), fun x y hxy ↦ by simpa [f', sub_sub_sub_cancel_right] using hf hxy⟩
  obtain ⟨p⟩ := hG.preconnected u.1 v.1
  have hp : Even p.length := (walk_parity_of_isBipartiteWith hBW p).1 (Or.inl ⟨u.2, v.2⟩)
  simpa [f'] using (hf'.even_iff_of_walk p).mp hp

private lemma odd_sub_of_opp_class {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {B W : Set V} (hBW : G.IsBipartiteWith B W) {f : V → ℤ}
    (hf : ∀ ⦃x y : V⦄, G.Adj x y → |f x - f y| = 1) (u : B) (w : W) :
    Odd (f u.1 - f w.1) := by
  let f' : V → ℤ := fun x ↦ f x - f u.1
  have hf' : isStandardHeight G u.1 f' :=
    ⟨sub_self (f u.1), fun x y hxy ↦ by simpa [f', sub_sub_sub_cancel_right] using hf hxy⟩
  obtain ⟨p⟩ := hG.preconnected u.1 w.1
  have hp : Odd p.length := (walk_parity_of_isBipartiteWith hBW p).2 (Or.inl ⟨u.2, w.2⟩)
  rw [← Int.not_even_iff_odd]
  intro hev
  exact Nat.not_even_iff_odd.mpr hp ((hf'.even_iff_of_walk p).mpr (by simpa [f'] using hev))

private lemma two_mul_sub_decimateHeight {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {B W : Set V} (hBW : G.IsBipartiteWith B W) {f : V → ℤ}
    (hf : ∀ ⦃x y : V⦄, G.Adj x y → |f x - f y| = 1) (b₀ u v : B) :
    2 * (decimateHeight B b₀ f u - decimateHeight B b₀ f v) = f u.1 - f v.1 := by
  have hu : f u.1 - f b₀.1 = 2 * decimateHeight B b₀ f u :=
    (Int.two_mul_ediv_two_of_even (even_sub_of_same_class hG hBW hf u b₀)).symm
  have hv : f v.1 - f b₀.1 = 2 * decimateHeight B b₀ f v :=
    (Int.two_mul_ediv_two_of_even (even_sub_of_same_class hG hBW hf v b₀)).symm
  omega

/-- Decimating a standard height function on `G` produces a rooted lazy height function on
`auxGraph G B`. -/
theorem isLazyHeight_decimateHeight {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {B W : Set V} (hBW : G.IsBipartiteWith B W) {o : V} (b₀ : B) {f : V → ℤ}
    (hf : isStandardHeight G o f) :
    isLazyHeight (auxGraph G B) b₀ (decimateHeight B b₀ f) := by
  refine ⟨by simp [decimateHeight_def], fun u v huv ↦ ?_⟩
  obtain ⟨_, w, _, huw, hvw⟩ := (auxGraph_adj G B u v).mp huv
  have h1 : |f u.1 - f w| = 1 := hf.2 huw
  have h2 : |f v.1 - f w| = 1 := hf.2 hvw
  have hmul := two_mul_sub_decimateHeight hG hBW hf.2 b₀ u v
  rcases abs_le.mp (le_of_eq h1) with ⟨_, _⟩
  rcases abs_le.mp (le_of_eq h2) with ⟨_, _⟩
  rw [abs_le]
  omega

/-- Decimation maps `standardHeights G o` into `lazyHeights (auxGraph G B) b₀`. -/
theorem decimateHeight_mem_lazyHeights {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (o : V) (b₀ : B)
    {f : V → ℤ} (hf : f ∈ standardHeights G o) :
    decimateHeight B b₀ f ∈ lazyHeights (auxGraph G B) b₀ :=
  (mem_lazyHeights_iff (auxGraph_connected hG hBW hcard)).mpr
    (isLazyHeight_decimateHeight hG hBW b₀ ((mem_standardHeights_iff hG).mp hf))

/-- Characterization of zero edges of `decimateHeight B b₀ f` in `auxGraph G B`. -/
theorem zeroEdgeSet_decimateHeight_iff {V : Type*}
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} [Fintype B]
    (hBW : G.IsBipartiteWith B W) {o : V} (b₀ : B) {f : V → ℤ}
    (hf : isStandardHeight G o f) (u v : B) :
    s(u, v) ∈ zeroEdgeSet (auxGraph G B) (decimateHeight B b₀ f) ↔
      (auxGraph G B).Adj u v ∧ f u.1 = f v.1 := by
  rw [mk_mem_zeroEdgeSet_iff]
  have hmul := two_mul_sub_decimateHeight hG hBW hf.2 b₀ u v
  refine and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- The number `t_B(g)` of vertices `w ∈ W` on whose `G`-neighborhood `g : B → ℤ` is constant. -/
noncomputable def constNeighborCount {V : Type*} (G : SimpleGraph V) [Fintype V]
    {B : Set V} (W : Set V) [Fintype W] (g : B → ℤ) : ℕ := by
  classical
  exact ((Finset.univ : Finset W).filter
    (fun w ↦ ∀ u₁ u₂ : B, G.Adj u₁.1 w.1 → G.Adj u₂.1 w.1 → g u₁ = g u₂)).card

/-- Definitional characterization of `constNeighborCount`. -/
theorem constNeighborCount_def {V : Type*} (G : SimpleGraph V) [Fintype V]
    {B : Set V} (W : Set V) [Fintype W] (g : B → ℤ) :
    constNeighborCount G W g = by
      classical
      exact ((Finset.univ : Finset W).filter
        (fun w ↦ ∀ u₁ u₂ : B, G.Adj u₁.1 w.1 → G.Adj u₂.1 w.1 → g u₁ = g u₂)).card :=
  rfl

/-- `constNeighborCount G W g` depends only on the full zero set `zeroEdgeSet (auxGraph G B) g`. -/
theorem constNeighborCount_eq_of_zeroEdgeSet_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {B W : Set V} [Fintype B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) {g₁ g₂ : B → ℤ}
    (heq : zeroEdgeSet (auxGraph G B) g₁ = zeroEdgeSet (auxGraph G B) g₂) :
    constNeighborCount G W g₁ = constNeighborCount G W g₂ := by
  classical
  rw [constNeighborCount_def, constNeighborCount_def]
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hiff : ∀ u₁ u₂ : B, G.Adj u₁.1 w.1 → G.Adj u₂.1 w.1 → (g₁ u₁ = g₁ u₂ ↔ g₂ u₁ = g₂ u₂) := by
    intro u₁ u₂ hu₁ hu₂
    by_cases hu : u₁ = u₂
    · subst hu; simp
    · have hadj : (auxGraph G B).Adj u₁ u₂ :=
        ⟨hu, w.1, Set.disjoint_right.mp hBW.disjoint w.2, hu₁, hu₂⟩
      have h1 := (mk_mem_zeroEdgeSet_iff (G := auxGraph G B) (g := g₁)).trans (and_iff_right hadj)
      have h2 := (mk_mem_zeroEdgeSet_iff (G := auxGraph G B) (g := g₂)).trans (and_iff_right hadj)
      rw [← h1, ← h2, heq]
  exact ⟨fun h u₁ u₂ hu₁ hu₂ ↦ (hiff u₁ u₂ hu₁ hu₂).mp (h u₁ u₂ hu₁ hu₂),
    fun h u₁ u₂ hu₁ hu₂ ↦ (hiff u₁ u₂ hu₁ hu₂).mpr (h u₁ u₂ hu₁ hu₂)⟩

/-- Explicit weight function on full zero sets `A ⊆ E(S_B)` recovering
`2 ^ constNeighborCount G W g` whenever `A = zeroEdgeSet (auxGraph G B) g`. -/
noncomputable def auxZeroSetWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (B W : Set V) [Fintype W] (A : Finset (Sym2 B)) : ℝ := by
  classical
  exact (2 : ℝ) ^ ((Finset.univ : Finset W).filter (fun w ↦
    ∀ u₁ u₂ : B, u₁ ≠ u₂ → G.Adj u₁.1 w.1 → G.Adj u₂.1 w.1 → s(u₁, u₂) ∈ A)).card

/-- Definitional equation for `auxZeroSetWeight`. -/
theorem auxZeroSetWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (B W : Set V) [Fintype W] (A : Finset (Sym2 B)) :
    auxZeroSetWeight G B W A = by
      classical
      exact (2 : ℝ) ^ ((Finset.univ : Finset W).filter (fun w ↦
        ∀ u₁ u₂ : B, u₁ ≠ u₂ → G.Adj u₁.1 w.1 → G.Adj u₂.1 w.1 → s(u₁, u₂) ∈ A)).card :=
  rfl

/-- `auxZeroSetWeight` is always at least `1`. -/
theorem one_le_auxZeroSetWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (B W : Set V) [Fintype W] (A : Finset (Sym2 B)) :
    1 ≤ auxZeroSetWeight G B W A := by
  classical
  rw [auxZeroSetWeight_def]
  exact one_le_pow₀ (by norm_num)

/-- `auxZeroSetWeight` is always strictly positive. -/
theorem auxZeroSetWeight_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (B W : Set V) [Fintype W] (A : Finset (Sym2 B)) :
    0 < auxZeroSetWeight G B W A :=
  lt_of_lt_of_le zero_lt_one (one_le_auxZeroSetWeight G B W A)

/-- Evaluating `auxZeroSetWeight` at `zeroEdgeSet (auxGraph G B) g` gives
`(2 : ℝ) ^ constNeighborCount G W g`. -/
@[simp]
theorem auxZeroSetWeight_zeroEdgeSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {B W : Set V} [Fintype B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (g : B → ℤ) :
    auxZeroSetWeight G B W (zeroEdgeSet (auxGraph G B) g) =
      (2 : ℝ) ^ constNeighborCount G W g := by
  classical
  rw [auxZeroSetWeight_def, constNeighborCount_def]
  congr 2; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h u₁ u₂ hu₁ hu₂ ↦ ?_, fun h u₁ u₂ hu hu₁ hu₂ ↦ mk_mem_zeroEdgeSet_iff.mpr
    ⟨⟨hu, w.1, Set.disjoint_right.mp hBW.disjoint w.2, hu₁, hu₂⟩, h u₁ u₂ hu₁ hu₂⟩⟩
  by_cases hu : u₁ = u₂
  · subst hu; rfl
  · exact (mk_mem_zeroEdgeSet_iff.mp (h u₁ u₂ hu hu₁ hu₂)).2

private noncomputable def extendRightVal {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} (hBW : G.IsBipartiteWith B W)
    (hcard : 2 ≤ Fintype.card V) (g : B → ℤ) (w : W) (b : Bool) : ℤ := by
  classical
  let u₀ := Classical.choose (exists_adj_left_of_right hG hBW hcard w)
  exact if ∀ u₁ u₂ : B, G.Adj u₁.1 w.1 → G.Adj u₂.1 w.1 → g u₁ = g u₂ then
    if b then 2 * g u₀ + 1 else 2 * g u₀ - 1
  else if ∃ u₁ : B, G.Adj u₁.1 w.1 ∧ g u₁ = g u₀ + 1 then 2 * g u₀ + 1 else 2 * g u₀ - 1

private lemma abs_sub_le_one_on_neighbor {V : Type*}
    {G : SimpleGraph V} {B W : Set V} (hBW : G.IsBipartiteWith B W)
    {b₀ : B} {g : B → ℤ} (hg : isLazyHeight (auxGraph G B) b₀ g)
    {w : W} {u₁ u₂ : B} (hu₁ : G.Adj u₁.1 w.1) (hu₂ : G.Adj u₂.1 w.1) :
    |g u₁ - g u₂| ≤ 1 := by
  by_cases hu : u₁ = u₂
  · subst hu; simp
  · exact hg.2 ⟨hu, w.1, Set.disjoint_right.mp hBW.disjoint w.2, hu₁, hu₂⟩

private lemma exists_sub_one_of_not_const_not_add_one {V : Type*}
    {G : SimpleGraph V} {B W : Set V} (hBW : G.IsBipartiteWith B W)
    {b₀ : B} {g : B → ℤ} (hg : isLazyHeight (auxGraph G B) b₀ g)
    (w : W) (u₀ : B) (hu₀ : G.Adj u₀.1 w.1)
    (hconst : ¬∀ u₁ u₂ : B, G.Adj u₁.1 w.1 → G.Adj u₂.1 w.1 → g u₁ = g u₂)
    (hex : ¬∃ u₁ : B, G.Adj u₁.1 w.1 ∧ g u₁ = g u₀ + 1) :
    ∃ u₂ : B, G.Adj u₂.1 w.1 ∧ g u₂ = g u₀ - 1 := by
  by_contra hno; push Not at hno; apply hconst; intro a c ha hc
  rcases abs_le.mp (abs_sub_le_one_on_neighbor hBW hg ha hu₀) with ⟨_, _⟩
  rcases abs_le.mp (abs_sub_le_one_on_neighbor hBW hg hc hu₀) with ⟨_, _⟩
  have ha1 : g a ≠ g u₀ + 1 := fun h ↦ hex ⟨a, ha, h⟩
  have ha2 : g a ≠ g u₀ - 1 := fun h ↦ hno a ha h
  have hc1 : g c ≠ g u₀ + 1 := fun h ↦ hex ⟨c, hc, h⟩
  have hc2 : g c ≠ g u₀ - 1 := fun h ↦ hno c hc h
  omega

private lemma abs_two_mul_sub_extendRightVal {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} (hBW : G.IsBipartiteWith B W)
    (hcard : 2 ≤ Fintype.card V) {b₀ : B} {g : B → ℤ} (hg : isLazyHeight (auxGraph G B) b₀ g)
    (w : W) (b : Bool) {u : B} (hu : G.Adj u.1 w.1) :
    |2 * g u - extendRightVal hG hBW hcard g w b| = 1 := by
  classical
  rw [extendRightVal]
  set u₀ := Classical.choose (exists_adj_left_of_right hG hBW hcard w)
  have hu₀ : G.Adj u₀.1 w.1 := Classical.choose_spec (exists_adj_left_of_right hG hBW hcard w)
  rcases abs_le.mp (abs_sub_le_one_on_neighbor hBW hg hu hu₀) with ⟨_, _⟩
  by_cases hconst : ∀ u₁ u₂ : B, G.Adj u₁.1 w.1 → G.Adj u₂.1 w.1 → g u₁ = g u₂
  · rw [ite_eq_left hconst, hconst u u₀ hu hu₀]
    cases b <;> simp
  · rw [ite_eq_right hconst]
    by_cases hex : ∃ u₁ : B, G.Adj u₁.1 w.1 ∧ g u₁ = g u₀ + 1
    · rw [ite_eq_left hex]
      obtain ⟨u₁, hu₁, hgu₁⟩ := hex
      rcases abs_le.mp (abs_sub_le_one_on_neighbor hBW hg hu hu₁) with ⟨_, _⟩
      rcases (by omega : g u = g u₀ ∨ g u = g u₀ + 1) with h | h <;> rw [h]
      · rw [show 2 * g u₀ - (2 * g u₀ + 1) = -1 by ring, abs_neg, abs_one]
      · rw [show 2 * (g u₀ + 1) - (2 * g u₀ + 1) = 1 by ring, abs_one]
    · rw [ite_eq_right hex]
      obtain ⟨u₂, hu₂, hgu₂⟩ :=
        exists_sub_one_of_not_const_not_add_one hBW hg w u₀ hu₀ hconst hex
      rcases abs_le.mp (abs_sub_le_one_on_neighbor hBW hg hu hu₂) with ⟨_, _⟩
      rcases (by omega : g u = g u₀ ∨ g u = g u₀ - 1) with h | h <;> rw [h]
      · rw [show 2 * g u₀ - (2 * g u₀ - 1) = 1 by ring, abs_one]
      · rw [show 2 * (g u₀ - 1) - (2 * g u₀ - 1) = -1 by ring, abs_neg, abs_one]

private lemma eq_extendRightVal_of_standard {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} (hBW : G.IsBipartiteWith B W)
    (hcard : 2 ≤ Fintype.card V) {b₀ : B} {g : B → ℤ} (hg : isLazyHeight (auxGraph G B) b₀ g)
    {f : V → ℤ} (hf : isStandardHeight G b₀.1 f) (hdec : decimateHeight B b₀ f = g)
    (w : W) (b : Bool)
    (hb : (∀ u₁ u₂ : B, G.Adj u₁.1 w.1 → G.Adj u₂.1 w.1 → g u₁ = g u₂) →
      b = decide (f w.1 =
        2 * g (Classical.choose (exists_adj_left_of_right hG hBW hcard w)) + 1)) :
    extendRightVal hG hBW hcard g w b = f w.1 := by
  classical
  have hB : ∀ u : B, f u.1 = 2 * g u := fun u ↦ by
    have hmul := two_mul_sub_decimateHeight hG hBW hf.2 b₀ u b₀
    simp only [hf.1, sub_zero, hdec, hg.1] at hmul
    omega
  rw [extendRightVal]
  set u₀ := Classical.choose (exists_adj_left_of_right hG hBW hcard w)
  have hu₀ : G.Adj u₀.1 w.1 := Classical.choose_spec (exists_adj_left_of_right hG hBW hcard w)
  have hadj0 : |f u₀.1 - f w.1| = 1 := hf.2 hu₀
  rw [hB u₀] at hadj0
  rcases abs_le.mp (le_of_eq hadj0) with ⟨_, _⟩
  by_cases hconst : ∀ u₁ u₂ : B, G.Adj u₁.1 w.1 → G.Adj u₂.1 w.1 → g u₁ = g u₂
  · rw [ite_eq_left hconst, hb hconst]
    rcases (abs_eq (by norm_num)).mp hadj0 with h | h
    · rw [show f w.1 = 2 * g u₀ - 1 by omega]
      simp [show 2 * g u₀ - 1 ≠ 2 * g u₀ + 1 by omega]
    · rw [show f w.1 = 2 * g u₀ + 1 by omega]; simp
  · rw [ite_eq_right hconst]
    by_cases hex : ∃ u₁ : B, G.Adj u₁.1 w.1 ∧ g u₁ = g u₀ + 1
    · rw [ite_eq_left hex]
      obtain ⟨u₁, hu₁, hgu₁⟩ := hex
      have hadj1 : |f u₁.1 - f w.1| = 1 := hf.2 hu₁
      rw [hB u₁, hgu₁] at hadj1
      rcases abs_le.mp (le_of_eq hadj1) with ⟨_, _⟩; omega
    · rw [ite_eq_right hex]
      obtain ⟨u₂, hu₂, hgu₂⟩ :=
        exists_sub_one_of_not_const_not_add_one hBW hg w u₀ hu₀ hconst hex
      have hadj2 : |f u₂.1 - f w.1| = 1 := hf.2 hu₂
      rw [hB u₂, hgu₂] at hadj2
      rcases abs_le.mp (le_of_eq hadj2) with ⟨_, _⟩; omega

private noncomputable def fiberDecimateEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    {g : B → ℤ} (hg : g ∈ lazyHeights (auxGraph G B) b₀) :
    {f : V → ℤ // f ∈ standardHeights G b₀.1 ∧ decimateHeight B b₀ f = g} ≃
      ({w : W // ∀ u₁ u₂ : B, G.Adj u₁.1 w.1 → G.Adj u₂.1 w.1 → g u₁ = g u₂} → Bool) := by
  classical
  have hg_lazy : isLazyHeight (auxGraph G B) b₀ g :=
    (mem_lazyHeights_iff (auxGraph_connected hG hBW hcard)).mp hg
  let P : W → Prop := fun w ↦ ∀ u₁ u₂ : B, G.Adj u₁.1 w.1 → G.Adj u₂.1 w.1 → g u₁ = g u₂
  refine
    { toFun := fun f w ↦ decide (f.1 w.1.1 =
        2 * g (Classical.choose (exists_adj_left_of_right hG hBW hcard w.1)) + 1)
      invFun := fun σ ↦ ⟨fun v ↦ if hv : v ∈ B then 2 * g ⟨v, hv⟩ else
        let w : W := ⟨v, (notMem_left_iff_mem_right hG hBW hcard v).mp hv⟩
        extendRightVal hG hBW hcard g w (if hP : P w then σ ⟨w, hP⟩ else true), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · refine ⟨(mem_standardHeights_iff hG).mpr ⟨by simp [b₀.2, hg_lazy.1], fun x y hxy ↦ ?_⟩, ?_⟩
    · rcases hBW.mem_of_adj hxy with ⟨hxB, hyW⟩ | ⟨hxW, hyB⟩
      · have hyB : y ∉ B := Set.disjoint_right.mp hBW.disjoint hyW
        simp only [hxB, ↓reduceDIte, hyB]
        exact abs_two_mul_sub_extendRightVal hG hBW hcard hg_lazy
          ⟨y, (notMem_left_iff_mem_right hG hBW hcard y).mp hyB⟩ _ (u := ⟨x, hxB⟩) hxy
      · have hxB : x ∉ B := Set.disjoint_right.mp hBW.disjoint hxW
        simp only [hxB, ↓reduceDIte, hyB]; rw [abs_sub_comm]
        exact abs_two_mul_sub_extendRightVal hG hBW hcard hg_lazy
          ⟨x, (notMem_left_iff_mem_right hG hBW hcard x).mp hxB⟩ _ (u := ⟨y, hyB⟩) hxy.symm
    · ext u; simp [decimateHeight_def, u.2, b₀.2, hg_lazy.1]
  · intro f; ext v
    have hf : isStandardHeight G b₀.1 f.1 := (mem_standardHeights_iff hG).mp f.2.1
    by_cases hv : v ∈ B
    · simp only [hv, ↓reduceDIte]
      have hmul := two_mul_sub_decimateHeight hG hBW hf.2 b₀ ⟨v, hv⟩ b₀
      simp only [hf.1, sub_zero, f.2.2, hg_lazy.1] at hmul; omega
    · simp only [hv, ↓reduceDIte]
      exact eq_extendRightVal_of_standard hG hBW hcard hg_lazy hf f.2.2
        ⟨v, (notMem_left_iff_mem_right hG hBW hcard v).mp hv⟩ _ (fun hP ↦ dite_eq_left hP)
  · intro σ; ext ⟨w, hw⟩
    have hwB : w.1 ∉ B := Set.disjoint_right.mp hBW.disjoint w.2
    simp only [hwB, ↓reduceDIte]
    change decide (extendRightVal hG hBW hcard g w (if hP' : P w then σ ⟨w, hP'⟩ else true) =
      2 * g (Classical.choose (exists_adj_left_of_right hG hBW hcard w)) + 1) = σ ⟨w, hw⟩
    rw [dite_eq_left (hw : P w), extendRightVal, ite_eq_left (hw : P w)]
    cases σ ⟨w, hw⟩ <;> simp; omega

/-- Fiber cardinality formula: for every `g ∈ lazyHeights (auxGraph G B) b₀`, the number of
standard height functions on `G` decimating to `g` equals `2 ^ constNeighborCount G W g`. -/
theorem card_decimateHeight_fiber {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B)
    {g : B → ℤ} (hg : g ∈ lazyHeights (auxGraph G B) b₀) :
    ((standardHeights G b₀.1).filter (fun f ↦ decimateHeight B b₀ f = g)).card =
      2 ^ constNeighborCount G W g := by
  classical
  let e := fiberDecimateEquiv hG hBW hcard b₀ hg
  have hcard1 : ((standardHeights G b₀.1).filter (fun f ↦ decimateHeight B b₀ f = g)).card =
      Fintype.card
        ({w : W // ∀ u₁ u₂ : B, G.Adj u₁.1 w.1 → G.Adj u₂.1 w.1 → g u₁ = g u₂} → Bool) :=
    Finset.card_bij (fun f hf ↦ e ⟨f, Finset.mem_filter.mp hf⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective h))
      (fun σ _ ↦ ⟨(e.symm σ).1, Finset.mem_filter.mpr (e.symm σ).2, e.apply_symm_apply σ⟩)
  rw [hcard1, Fintype.card_fun, Fintype.card_bool, constNeighborCount_def]
  congr 1; rw [Fintype.card_subtype]
  refine Finset.card_bij (fun w _ ↦ w) (fun w hw ↦ by simpa using hw)
    (fun _ _ _ _ h ↦ h) (fun w hw ↦ ⟨w, by simpa using hw, rfl⟩)

/-- Fiber cardinality formula at any root `o : V`. -/
theorem card_filter_decimateHeight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (o : V) (b₀ : B)
    {g : B → ℤ} (hg : g ∈ lazyHeights (auxGraph G B) b₀) :
    ((standardHeights G o).filter (fun f ↦ decimateHeight B b₀ f = g)).card =
      2 ^ constNeighborCount G W g := by
  rw [← card_decimateHeight_fiber hG hBW hcard b₀ hg]
  let r := rerootStandardEquiv hG o b₀.1
  refine card_eq_of_subtype_equiv
    { toFun := fun f ↦ ⟨(r ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).1,
        Finset.mem_filter.mpr ⟨(r ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).2,
          Eq.trans (by ext u; simp [r, decimateHeight_def]) (Finset.mem_filter.mp f.2).2⟩⟩
      invFun := fun f' ↦ ⟨(r.symm ⟨f'.1, (Finset.mem_filter.mp f'.2).1⟩).1,
        Finset.mem_filter.mpr ⟨(r.symm ⟨f'.1, (Finset.mem_filter.mp f'.2).1⟩).2,
          Eq.trans (by ext u; simp [r, decimateHeight_def]) (Finset.mem_filter.mp f'.2).2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by ext x; simp [r])
      right_inv := fun _ ↦ Subtype.ext (by ext x; simp [r]) }

/-- Every `g ∈ lazyHeights (auxGraph G B) b₀` arises as `decimateHeight B b₀ f` for some
`f ∈ standardHeights G o`. -/
theorem decimateHeight_surjective {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (o : V) (b₀ : B)
    {g : B → ℤ} (hg : g ∈ lazyHeights (auxGraph G B) b₀) :
    ∃ f ∈ standardHeights G o, decimateHeight B b₀ f = g := by
  let _ : Fintype W := Fintype.ofFinite W
  have hpos : 0 < ((standardHeights G o).filter (fun f ↦ decimateHeight B b₀ f = g)).card := by
    rw [card_filter_decimateHeight hG hBW hcard o b₀ hg]
    exact pow_pos (by norm_num) _
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
  exact ⟨f, (Finset.mem_filter.mp hf).1, (Finset.mem_filter.mp hf).2⟩

/-- Single-class marginal identity: total cardinality of `standardHeights G o` and fiber
cardinalities under `decimateHeight B b₀`. -/
theorem marginal_decimateHeight_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (o : V) (b₀ : B) :
    (standardHeights G o).card =
        ∑ g ∈ lazyHeights (auxGraph G B) b₀, 2 ^ constNeighborCount G W g ∧
      ∀ g ∈ lazyHeights (auxGraph G B) b₀,
        ((standardHeights G o).filter (fun f ↦ decimateHeight B b₀ f = g)).card =
          2 ^ constNeighborCount G W g := by
  refine ⟨?_, fun g hg ↦ card_filter_decimateHeight hG hBW hcard o b₀ hg⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := decimateHeight B b₀)
    (s := standardHeights G o) (t := lazyHeights (auxGraph G B) b₀)
    (fun f hf ↦ decimateHeight_mem_lazyHeights hG hBW hcard o b₀ hf)
  rw [hfib]
  exact Finset.sum_congr rfl fun g hg ↦ card_filter_decimateHeight hG hBW hcard o b₀ hg

end DecimationMarginal

/-! ### Part C: Range Decomposition -/

section RangeDecomposition

private lemma decimateHeight_range_bounds {V : Type*}
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} [Fintype B]
    (hBW : G.IsBipartiteWith B W) (b₀ : B) {f : V → ℤ}
    (hf : ∀ ⦃u v : V⦄, G.Adj u v → |f u - f v| = 1) :
    ∃ uMax uMin : B,
      f uMax.1 - f uMin.1 = 2 * (@heightRange B _ ⟨b₀⟩ (decimateHeight B b₀ f) : ℤ) ∧
      ∀ u : B, f uMin.1 ≤ f u.1 ∧ f u.1 ≤ f uMax.1 := by
  obtain ⟨uMax, uMin, hu⟩ := @exists_sub_eq_heightRange B _ ⟨b₀⟩ (decimateHeight B b₀ f)
  refine ⟨uMax, uMin, ?_, fun u ↦ ?_⟩
  · have hmul := two_mul_sub_decimateHeight hG hBW hf b₀ uMax uMin
    omega
  · have h1 := two_mul_sub_decimateHeight hG hBW hf b₀ u uMin
    have h2 := two_mul_sub_decimateHeight hG hBW hf b₀ uMax u
    have hs1 := @sub_le_heightRange B _ ⟨b₀⟩ (decimateHeight B b₀ f) u uMin
    have hs2 := @sub_le_heightRange B _ ⟨b₀⟩ (decimateHeight B b₀ f) uMax u
    omega

/-- Pointwise range decomposition: for any unit-step function `f : V → ℤ` on a connected
bipartite graph `G`, `heightRange f` splits into `1` plus the height ranges of its two class
decimations. -/
theorem heightRange_eq_one_add_decimateHeight {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} [Fintype B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (b₀ : B) (w₀ : W)
    {f : V → ℤ} (hf : ∀ ⦃u v : V⦄, G.Adj u v → |f u - f v| = 1) :
    @heightRange V _ hG.nonempty f =
      1 + @heightRange B _ ⟨b₀⟩ (decimateHeight B b₀ f) +
        @heightRange W _ ⟨w₀⟩ (decimateHeight W w₀ f) := by
  obtain ⟨uMax, uMin, huRange, huBnd⟩ := decimateHeight_range_bounds hG hBW b₀ hf
  obtain ⟨wMax, wMin, hwRange, hwBnd⟩ := decimateHeight_range_bounds hG hBW.symm w₀ hf
  obtain ⟨w₁, huMaxAdj⟩ := exists_adj_right_of_left hG hBW hcard uMax
  obtain ⟨u₁, hwMaxAdj⟩ := exists_adj_left_of_right hG hBW hcard wMax
  obtain ⟨w₂, huMinAdj⟩ := exists_adj_right_of_left hG hBW hcard uMin
  obtain ⟨u₂, hwMinAdj⟩ := exists_adj_left_of_right hG hBW hcard wMin
  rcases abs_le.mp (le_of_eq (hf huMaxAdj)) with ⟨_, _⟩
  rcases abs_le.mp (le_of_eq (hf hwMaxAdj)) with ⟨_, _⟩
  rcases abs_le.mp (le_of_eq (hf huMinAdj)) with ⟨_, _⟩
  rcases abs_le.mp (le_of_eq (hf hwMinAdj)) with ⟨_, _⟩
  have hw₁_le := (hwBnd w₁).2
  have hu₁_le := (huBnd u₁).2
  have hw₂_ge := (hwBnd w₂).1
  have hu₂_ge := (huBnd u₂).1
  have hoddMax : f uMax.1 ≠ f wMax.1 := by
    intro heq
    have h := odd_sub_of_opp_class hG hBW hf uMax wMax
    rw [heq, sub_self] at h
    exact (by decide : ¬Odd (0 : ℤ)) h
  have hoddMin : f uMin.1 ≠ f wMin.1 := by
    intro heq
    have h := odd_sub_of_opp_class hG hBW hf uMin wMin
    rw [heq, sub_self] at h
    exact (by decide : ¬Odd (0 : ℤ)) h
  obtain ⟨xMax, xMin, hxRange⟩ := @exists_sub_eq_heightRange V _ hG.nonempty f
  have hxMax_le : f xMax ≤ max (f uMax.1) (f wMax.1) := by
    rcases mem_left_or_right_of_isBipartiteWith hG hBW hcard xMax with hx | hx
    · exact le_trans (huBnd ⟨xMax, hx⟩).2 (le_max_left _ _)
    · exact le_trans (hwBnd ⟨xMax, hx⟩).2 (le_max_right _ _)
  have hxMin_ge : min (f uMin.1) (f wMin.1) ≤ f xMin := by
    rcases mem_left_or_right_of_isBipartiteWith hG hBW hcard xMin with hx | hx
    · exact le_trans (min_le_left _ _) (huBnd ⟨xMin, hx⟩).1
    · exact le_trans (min_le_right _ _) (hwBnd ⟨xMin, hx⟩).1
  have hle_uu := @sub_le_heightRange V _ hG.nonempty f uMax.1 uMin.1
  have hle_uw := @sub_le_heightRange V _ hG.nonempty f uMax.1 wMin.1
  have hle_wu := @sub_le_heightRange V _ hG.nonempty f wMax.1 uMin.1
  have hle_ww := @sub_le_heightRange V _ hG.nonempty f wMax.1 wMin.1
  omega

/-- The decimated quotient expected range on bipartition class `B` with witness `b₀ : B`. -/
noncomputable def decimatedQuotientExpectedRange {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B W : Set V) [Fintype B] [DecidableEq B] [Fintype W] (b₀ : B) : ℝ :=
  (∑ g ∈ lazyHeights (auxGraph G B) b₀, (2 : ℝ) ^ constNeighborCount G W g)⁻¹ *
    ∑ g ∈ lazyHeights (auxGraph G B) b₀,
      (2 : ℝ) ^ constNeighborCount G W g *
        expectedStandardRange (quotientGraph (auxGraph G B) (zeroEdgeSet (auxGraph G B) g))

/-- Definitional equation for `decimatedQuotientExpectedRange`. -/
theorem decimatedQuotientExpectedRange_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) (B W : Set V) [Fintype B] [DecidableEq B] [Fintype W] (b₀ : B) :
    decimatedQuotientExpectedRange G B W b₀ =
      (∑ g ∈ lazyHeights (auxGraph G B) b₀, (2 : ℝ) ^ constNeighborCount G W g)⁻¹ *
        ∑ g ∈ lazyHeights (auxGraph G B) b₀,
          (2 : ℝ) ^ constNeighborCount G W g *
            expectedStandardRange
              (quotientGraph (auxGraph G B) (zeroEdgeSet (auxGraph G B) g)) :=
  rfl

private lemma decimatedQuotientExpectedRange_eq_avg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B] [Fintype W]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (o : V) (b₀ : B) :
    decimatedQuotientExpectedRange G B W b₀ =
      ((standardHeights G o).card : ℝ)⁻¹ *
        ∑ f ∈ standardHeights G o, (@heightRange B _ ⟨b₀⟩ (decimateHeight B b₀ f) : ℝ) := by
  have hm := marginal_decimateHeight_eq hG hBW hcard o b₀
  have hcard_eq : ((standardHeights G o).card : ℝ) =
      ∑ g ∈ lazyHeights (auxGraph G B) b₀, (2 : ℝ) ^ constNeighborCount G W g := by
    exact_mod_cast hm.1
  have hsum_eq : (∑ f ∈ standardHeights G o,
      (@heightRange B _ ⟨b₀⟩ (decimateHeight B b₀ f) : ℝ)) =
      ∑ g ∈ lazyHeights (auxGraph G B) b₀,
        (2 : ℝ) ^ constNeighborCount G W g * (@heightRange B _ ⟨b₀⟩ g : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := standardHeights G o)
      (t := lazyHeights (auxGraph G B) b₀) (g := decimateHeight B b₀)
      (fun f hf ↦ decimateHeight_mem_lazyHeights hG hBW hcard o b₀ hf)]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hcongr : (∑ f ∈ (standardHeights G o).filter (fun f ↦ decimateHeight B b₀ f = g),
        (@heightRange B _ ⟨b₀⟩ (decimateHeight B b₀ f) : ℝ)) =
        ∑ _f ∈ (standardHeights G o).filter (fun f ↦ decimateHeight B b₀ f = g),
          (@heightRange B _ ⟨b₀⟩ g : ℝ) :=
      Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hm.2 g hg]
    push_cast
    rfl
  rw [hcard_eq, hsum_eq]
  have hquot := @weightedLazyRange_eq_quotient_expectation B _ ⟨b₀⟩ _
    (auxGraph G B) (auxGraph_connected hG hBW hcard) b₀ (auxZeroSetWeight G B W)
  simp only [auxZeroSetWeight_zeroEdgeSet hBW] at hquot
  exact hquot.symm

/-- Expected range decimation identity: for a connected bipartite graph `G` on at least two
vertices with bipartition `(B, W)` and witnesses `b₀ : B`, `w₀ : W`, `expectedStandardRange G`
decomposes as `1` plus the two decimated quotient expected ranges. -/
theorem expectedStandardRange_eq_one_add_decimation {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B]
    [Fintype W] [DecidableEq W] (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V)
    (b₀ : B) (w₀ : W) :
    expectedStandardRange G =
      1 + decimatedQuotientExpectedRange G B W b₀ + decimatedQuotientExpectedRange G W B w₀ := by
  classical
  rw [@expectedStandardRange_eq V _ hG.nonempty _ G hG b₀.1,
    decimatedQuotientExpectedRange_eq_avg hG hBW hcard b₀.1 b₀,
    decimatedQuotientExpectedRange_eq_avg hG hBW.symm hcard b₀.1 w₀]
  have hsum : (∑ f ∈ standardHeights G b₀.1, (@heightRange V _ hG.nonempty f : ℝ)) =
      ∑ f ∈ standardHeights G b₀.1,
        (1 + (@heightRange B _ ⟨b₀⟩ (decimateHeight B b₀ f) : ℝ) +
          (@heightRange W _ ⟨w₀⟩ (decimateHeight W w₀ f) : ℝ)) := by
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    exact_mod_cast heightRange_eq_one_add_decimateHeight hG hBW hcard b₀ w₀
      ((mem_standardHeights_iff hG).mp hf).2
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, mul_add, mul_add]
  have hne : ((standardHeights G b₀.1).card : ℝ) ≠ 0 := by
    have hnonempty : (standardHeights G b₀.1).Nonempty :=
      (standardHeights_nonempty_iff hG b₀.1).mpr hBW.isBipartite
    exact Nat.cast_ne_zero.mpr hnonempty.card_pos.ne'
  rw [inv_mul_cancel₀ hne]

/-- Every quotient graph arising in `decimatedQuotientExpectedRange G B W b₀` has strictly fewer
vertices than `G`. -/
theorem card_quotientGraph_auxGraph_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} [Fintype B]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (g : B → ℤ) :
    Fintype.card (edgeSubgraph (zeroEdgeSet (auxGraph G B) g)).ConnectedComponent <
      Fintype.card V :=
  (Fintype.card_le_of_surjective _ (fun C ↦ C.exists_rep)).trans_lt
    (card_left_lt_of_isBipartiteWith hG hBW hcard)

end RangeDecomposition

/-! ### Part D: Common-Neighbour Reflection and Forest Bound -/

section ReflectionForestBound

private def posSubgraph {V : Type*} (G : SimpleGraph V) (f : V → ℤ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ f x ≠ 0 ∧ f y ≠ 0
  symm.symm _ _ := by rintro ⟨h, hx, hy⟩; exact ⟨h.symm, hy, hx⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

private noncomputable def flipPosComponent {V : Type*} (G : SimpleGraph V) (v : V)
    (f : V → ℤ) (x : V) : ℤ := by
  classical
  exact if (posSubgraph G f).Reachable v x then -f x else f x

private lemma abs_flipPosComponent {V : Type*} (G : SimpleGraph V) (v : V)
    (f : V → ℤ) (x : V) : |flipPosComponent G v f x| = |f x| := by
  rw [flipPosComponent]; split_ifs <;> simp

private lemma posSubgraph_flipPosComponent {V : Type*} (G : SimpleGraph V) (v : V)
    (f : V → ℤ) : posSubgraph G (flipPosComponent G v f) = posSubgraph G f := by
  ext x y; simp [posSubgraph, ← abs_pos, abs_flipPosComponent]

private lemma flipPosComponent_involutive {V : Type*} (G : SimpleGraph V) (v : V)
    (f : V → ℤ) : flipPosComponent G v (flipPosComponent G v f) = f := by
  ext x; rw [flipPosComponent, posSubgraph_flipPosComponent, flipPosComponent]; split_ifs <;> simp

private lemma flipPosComponent_mem_standardHeights {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {w v : V} {f : V → ℤ}
    (hf : f ∈ standardHeights G w) :
    flipPosComponent G v f ∈ standardHeights G w := by
  rw [mem_standardHeights_iff hG] at hf ⊢
  refine ⟨by rw [flipPosComponent]; split_ifs <;> simp [hf.1], fun x y hxy ↦ ?_⟩
  have hadj : |f x - f y| = 1 := hf.2 hxy
  rw [flipPosComponent, flipPosComponent]
  by_cases hx : (posSubgraph G f).Reachable v x <;>
    by_cases hy : (posSubgraph G f).Reachable v y
  · rw [ite_eq_left hx, ite_eq_left hy,
      show |-f x - -f y| = |f x - f y| by rw [← abs_neg]; ring_nf]
    exact hadj
  · rw [ite_eq_left hx, ite_eq_right hy]
    have hzero : f x = 0 ∨ f y = 0 := by
      by_contra hno; push Not at hno
      exact hy (hx.trans (SimpleGraph.Adj.reachable ⟨hxy, hno.1, hno.2⟩))
    rcases hzero with hz | hz
    · rw [hz] at hadj; rw [hz]; simpa using hadj
    · rw [hz] at hadj; rw [hz]; simpa using hadj
  · rw [ite_eq_right hx, ite_eq_left hy]
    have hzero : f x = 0 ∨ f y = 0 := by
      by_contra hno; push Not at hno
      exact hx (hy.trans (SimpleGraph.Adj.reachable ⟨hxy.symm, hno.2, hno.1⟩))
    rcases hzero with hz | hz
    · rw [hz] at hadj; rw [hz]; simpa using hadj
    · rw [hz] at hadj; rw [hz]; simpa using hadj
  · rw [ite_eq_right hx, ite_eq_right hy]; exact hadj

private lemma eq_of_reachable_posSubgraph {V : Type*} {G : SimpleGraph V} {w u v : V}
    {f : V → ℤ} (hf : isStandardHeight G w f) (hwu : G.Adj w u) (hwv : G.Adj w v)
    (hreach : (posSubgraph G f).Reachable v u) : f u = f v := by
  have hpos : ∀ {a b : V}, (posSubgraph G f).Reachable a b → (0 < f a ↔ 0 < f b) := by
    rintro a b ⟨p⟩
    induction p with
    | nil => exact Iff.rfl
    | @cons x y z hxy _ ih =>
      rcases abs_le.mp (le_of_eq (hf.2 hxy.1)) with ⟨_, _⟩
      have hx0 : f x ≠ 0 := hxy.2.1
      have hy0 : f y ≠ 0 := hxy.2.2
      exact (by omega : 0 < f x ↔ 0 < f y).trans ih
  have huv_pos := hpos hreach
  have hu1 := hf.2 hwu
  have hv1 := hf.2 hwv
  rw [hf.1, zero_sub, abs_neg] at hu1 hv1
  rcases (abs_eq (by norm_num)).mp hu1 with hu | hu <;>
    rcases (abs_eq (by norm_num)).mp hv1 with hv | hv <;> omega

/-- Common-neighbour reflection inequality: if distinct vertices `u` and `v` share a common
neighbor `w` in a connected bipartite graph `G`, at least half of all rooted standard height
functions on `G` satisfy `f u = f v`. -/
theorem two_mul_card_eq_on_common_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (_hbip : G.IsBipartite)
    {u v w : V} (_huv : u ≠ v) (hwu : G.Adj w u) (hwv : G.Adj w v) (o : V) :
    (standardHeights G o).card ≤
      2 * ((standardHeights G o).filter (fun f ↦ f u = f v)).card := by
  let r := rerootStandardEquiv hG o w
  have hcard_all : (standardHeights G o).card = (standardHeights G w).card :=
    card_eq_of_subtype_equiv r
  have hcard_eq : ((standardHeights G o).filter (fun f ↦ f u = f v)).card =
      ((standardHeights G w).filter (fun f ↦ f u = f v)).card :=
    card_eq_of_subtype_equiv
      { toFun := fun f ↦ ⟨(r ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).1,
          Finset.mem_filter.mpr ⟨(r ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).2, by
            simp [r, (Finset.mem_filter.mp f.2).2]⟩⟩
        invFun := fun f' ↦ ⟨(r.symm ⟨f'.1, (Finset.mem_filter.mp f'.2).1⟩).1,
          Finset.mem_filter.mpr ⟨(r.symm ⟨f'.1, (Finset.mem_filter.mp f'.2).1⟩).2, by
            simp only [r, rerootStandardEquiv_symm_apply]
            exact sub_left_inj.mpr (Finset.mem_filter.mp f'.2).2⟩⟩
        left_inv := fun _ ↦ Subtype.ext (by ext x; simp [r])
        right_inv := fun _ ↦ Subtype.ext (by ext x; simp [r]) }
  rw [hcard_all, hcard_eq]
  have hle_ne : ((standardHeights G w).filter (fun f ↦ ¬(f u = f v))).card ≤
      ((standardHeights G w).filter (fun f ↦ f u = f v)).card := by
    refine Finset.card_le_card_of_injOn (flipPosComponent G v) (fun f hf ↦ ?_)
      (fun _ _ _ _ h ↦ by
        simpa [flipPosComponent_involutive] using congrArg (flipPosComponent G v) h)
    obtain ⟨hf1, hf2⟩ := Finset.mem_filter.mp hf
    refine Finset.mem_filter.mpr ⟨flipPosComponent_mem_standardHeights hG hf1, ?_⟩
    have hf_std := (mem_standardHeights_iff hG).mp hf1
    have hnreach : ¬(posSubgraph G f).Reachable v u :=
      fun hreach ↦ hf2 (eq_of_reachable_posSubgraph hf_std hwu hwv hreach)
    rw [flipPosComponent, ite_eq_right hnreach, flipPosComponent,
      ite_eq_left SimpleGraph.Reachable.rfl]
    have hu1 := hf_std.2 hwu
    have hv1 := hf_std.2 hwv
    rw [hf_std.1, zero_sub, abs_neg] at hu1 hv1
    rcases (abs_eq (by norm_num)).mp hu1 with hu | hu <;>
      rcases (abs_eq (by norm_num)).mp hv1 with hv | hv <;> omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := standardHeights G w)
    (p := fun f ↦ f u = f v)
  omega

private noncomputable def contractStandardEquiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} (hBW : G.IsBipartiteWith B W)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) :
    {f : V → ℤ // f ∈ standardHeights G u ∧ f u = f v} ≃
      {f' : Quot (contractEdgeSetoid u v) → ℤ //
        f' ∈ standardHeights (contractEdgeGraph G u v) (Quot.mk (contractEdgeSetoid u v) u)} := by
  let q := Quot.mk (contractEdgeSetoid u v)
  let G' := contractEdgeGraph G u v
  have hG' : G'.Connected := contractEdgeGraph_connected hG u v
  refine
    { toFun := fun f ↦ ⟨Quot.lift f.1 (fun x y (hxy : x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) ↦
        by rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [f.2.2]), ?_⟩
      invFun := fun f' ↦ ⟨fun x ↦ f'.1 (q x), ?_⟩
      left_inv := fun f ↦ by ext x; rfl
      right_inv := fun f' ↦ by ext z; induction z using Quot.ind with | _ x => rfl }
  · have hf := (mem_standardHeights_iff hG).mp f.2.1
    rw [mem_standardHeights_iff hG']
    refine ⟨hf.1, fun a b hab ↦ ?_⟩
    obtain ⟨_, x, y, rfl, rfl, hxy⟩ := (contractEdgeGraph_adj G u v a b).mp hab
    exact hf.2 hxy
  · have hf' := (mem_standardHeights_iff hG').mp f'.2
    refine ⟨(mem_standardHeights_iff hG).mpr ⟨hf'.1, fun x y hxy ↦ ?_⟩, ?_⟩
    · have hne_q : q x ≠ q y := by
        intro hq
        rcases (quot_mk_contractEdgeSetoid_eq_iff u v x y).mp hq with
          rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact G.ne_of_adj hxy rfl
        · exact Set.disjoint_left.mp hBW.disjoint hv (hBW.mem_of_mem_adj hu hxy)
        · exact Set.disjoint_left.mp hBW.disjoint hu (hBW.mem_of_mem_adj hv hxy)
      exact hf'.2 ((contractEdgeGraph_adj G u v (q x) (q y)).mpr ⟨hne_q, x, y, rfl, rfl, hxy⟩)
    · exact congrArg f'.1 (quot_mk_contractEdgeSetoid_self u v)

private lemma reroot_forest_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {B : Set V} [Fintype B] [DecidableEq B]
    (o o' : V) (b₀ : B) (F : Finset (Sym2 B)) :
    (standardHeights G o).card = (standardHeights G o').card ∧
      ((standardHeights G o).filter
        (fun f ↦ F ⊆ zeroEdgeSet (auxGraph G B) (decimateHeight B b₀ f))).card =
      ((standardHeights G o').filter
        (fun f ↦ F ⊆ zeroEdgeSet (auxGraph G B) (decimateHeight B b₀ f))).card := by
  let r := rerootStandardEquiv hG o o'
  refine ⟨card_eq_of_subtype_equiv r, card_eq_of_subtype_equiv
    { toFun := fun f ↦ ⟨(r ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).1,
        Finset.mem_filter.mpr ⟨(r ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).2, by
          have hr : decimateHeight B b₀ (r ⟨f.1, (Finset.mem_filter.mp f.2).1⟩).1 =
              decimateHeight B b₀ f.1 := by ext a; simp [r, decimateHeight_def]
          rw [hr]; exact (Finset.mem_filter.mp f.2).2⟩⟩
      invFun := fun f' ↦ ⟨(r.symm ⟨f'.1, (Finset.mem_filter.mp f'.2).1⟩).1,
        Finset.mem_filter.mpr ⟨(r.symm ⟨f'.1, (Finset.mem_filter.mp f'.2).1⟩).2, by
          have hrs : decimateHeight B b₀ (r.symm ⟨f'.1, (Finset.mem_filter.mp f'.2).1⟩).1 =
              decimateHeight B b₀ f'.1 := by ext a; simp [r, decimateHeight_def]
          rw [hrs]; exact (Finset.mem_filter.mp f'.2).2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by ext x; simp [r])
      right_inv := fun _ ↦ Subtype.ext (by ext x; simp [r]) }⟩

/-- Forest bound: for any forest `F` in `auxGraph G B`,
`(standardHeights G o).card ≤ 2 ^ F.card * |{f ∈ standardHeights G o | F ⊆ A_{g_B}}|`. -/
theorem pow_two_mul_card_forest_subset_zeroEdgeSet_of_subset_edgeSet
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (o : V) (b₀ : B)
    {F : Finset (Sym2 B)} (hFG : (F : Set (Sym2 B)) ⊆ (auxGraph G B).edgeSet)
    (hF : (edgeSubgraph F).IsAcyclic) :
    (standardHeights G o).card ≤
      2 ^ F.card *
        ((standardHeights G o).filter
          (fun f ↦ F ⊆ zeroEdgeSet (auxGraph G B) (decimateHeight B b₀ f))).card := by
  classical
  suffices h : ∀ (k : ℕ) {V : Type _} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (hG : G.Connected) (B W : Set V) [Fintype B] [DecidableEq B]
      (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (o : V) (b₀ : B)
      (F : Finset (Sym2 B)), F.card = k → (F : Set (Sym2 B)) ⊆ (auxGraph G B).edgeSet →
      (edgeSubgraph F).IsAcyclic → (standardHeights G o).card ≤ 2 ^ k *
        ((standardHeights G o).filter
          (fun f ↦ F ⊆ zeroEdgeSet (auxGraph G B) (decimateHeight B b₀ f))).card from
    h F.card G hG B W hBW hcard o b₀ F rfl hFG hF
  intro k; induction k with
  | zero => intro V _ _ G hG B W _ _ hBW hcard o b₀ F hk _ _; rw [Finset.card_eq_zero.mp hk]; simp
  | succ m ih =>
    intro V _ _ G hG B W _ _ hBW hcard o b₀ F hk hFG hF
    obtain ⟨e, heF⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    induction e using Sym2.inductionOn with | _ u v =>
    obtain ⟨hne, w, hwB, hwu, hwv⟩ :=
      (auxGraph_adj G B u v).mp ((auxGraph G B).mem_edgeSet.mp (hFG heF))
    obtain ⟨hcard_reroot, hfilt_reroot⟩ := reroot_forest_card_eq hG o u.1 b₀ F
    rw [hcard_reroot, hfilt_reroot]
    have hrefl := two_mul_card_eq_on_common_neighbor hG hBW.isBipartite
      (fun h ↦ hne (Subtype.ext h)) hwu.symm hwv.symm u.1
    let q : V → Quot (contractEdgeSetoid u.1 v.1) := Quot.mk (contractEdgeSetoid u.1 v.1)
    let G' := contractEdgeGraph G u.1 v.1
    let B' : Set (Quot (contractEdgeSetoid u.1 v.1)) := q '' B
    let _ : Fintype B' := Fintype.ofFinite B'
    let _ : DecidableEq B' := Classical.decEq B'
    have hG' : G'.Connected := contractEdgeGraph_connected hG u.1 v.1
    have hBW' : G'.IsBipartiteWith B' (q '' W) := contractEdgeGraph_isBipartiteWith hBW u.2 v.2
    have hwW : w ∈ W := (notMem_left_iff_mem_right hG hBW hcard w).mp hwB
    have hcard' : 2 ≤ Fintype.card (Quot (contractEdgeSetoid u.1 v.1)) :=
      Fintype.one_lt_card_iff.mpr ⟨q u.1, q w, fun hq ↦
        Set.disjoint_left.mp hBW'.disjoint ⟨u.1, u.2, rfl⟩ ⟨w, hwW, hq.symm⟩⟩
    let b₀' : B' := ⟨q b₀.1, ⟨b₀.1, b₀.2, rfl⟩⟩
    let qB : B → B' := fun x ↦ ⟨q x.1, ⟨x.1, x.2, rfl⟩⟩
    have hqB_eq : ∀ x y : B, qB x = qB y ↔
        Quot.mk (contractEdgeSetoid u v) x = Quot.mk (contractEdgeSetoid u v) y := fun x y ↦ by
      simp only [qB, q, Subtype.ext_iff]
      rw [quot_mk_contractEdgeSetoid_eq_iff, quot_mk_contractEdgeSetoid_eq_iff]
      simp only [Subtype.ext_iff]
    let equivB : Quot (contractEdgeSetoid u v) ≃ B' :=
      Equiv.ofBijective (Quot.lift qB fun x y h ↦ (hqB_eq x y).mpr (Quot.sound h))
        ⟨fun a b ↦ by
           induction a using Quot.ind with | _ x =>
           induction b using Quot.ind with | _ y => exact fun hxy ↦ (hqB_eq x y).mp hxy,
         fun ⟨_, x, hx, rfl⟩ ↦ ⟨Quot.mk _ ⟨x, hx⟩, rfl⟩⟩
    obtain ⟨hcardF₀, hacycF₀⟩ := contractEdge_isAcyclic_map
      (fun e' he' ↦ (auxGraph G B).not_isDiag_of_mem_edgeSet (hFG he')) hF heF hne
    let F₀ := (F.erase s(u, v)).image (Sym2.map (Quot.mk (contractEdgeSetoid u v)))
    let F' := F₀.image (Sym2.map equivB)
    have hF'eq : F' = (F.erase s(u, v)).image (Sym2.map qB) := by
      dsimp only [F', F₀]; rw [Finset.image_image]
      exact Finset.image_congr fun e' _ ↦ by rw [← Sym2.map_comp]; rfl
    have hcardF' : F'.card = m := by
      rw [Finset.card_image_of_injective _ (Sym2.map.injective equivB.injective), hcardF₀, hk,
        Nat.add_sub_cancel]
    have hacycF' : (edgeSubgraph F').IsAcyclic := by
      let hiso : edgeSubgraph F₀ ≃g edgeSubgraph F' :=
        { toEquiv := equivB
          map_rel_iff' := by
            intro a b
            rw [edgeSubgraph_adj, edgeSubgraph_adj, equivB.injective.ne_iff]
            dsimp only [F']
            rw [← Sym2.map_mk equivB a b, (Sym2.map.injective equivB.injective).mem_finset_image] }
      exact hacycF₀.comap (hiso.symm : edgeSubgraph F' →g edgeSubgraph F₀) hiso.symm.injective
    have hadj_qB : ∀ (x : B) (w₁ : V), w₁ ∈ W → G.Adj x.1 w₁ → G'.Adj (qB x).1 (q w₁) :=
      fun x w₁ hw₁W hxw ↦ (contractEdgeGraph_adj G u.1 v.1 (qB x).1 (q w₁)).mpr
        ⟨fun hq ↦ Set.disjoint_left.mp hBW'.disjoint (qB x).2 ⟨w₁, hw₁W, hq.symm⟩,
          x.1, w₁, rfl, rfl, hxw⟩
    have hF'G' : (F' : Set (Sym2 B')) ⊆ (auxGraph G' B').edgeSet := by
      intro e' he'
      rw [Finset.mem_coe, hF'eq] at he'
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he'
      rw [Finset.mem_erase] at he₀
      induction e₀ using Sym2.inductionOn with | _ a b =>
      obtain ⟨hab_ne, w₁, hw₁B, haw₁, hbw₁⟩ :=
        (auxGraph_adj G B a b).mp ((auxGraph G B).mem_edgeSet.mp (hFG he₀.2))
      have hne_qB : qB a ≠ qB b := fun hq ↦ by
        rw [hqB_eq, quot_mk_contractEdgeSetoid_eq_iff] at hq
        rcases hq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab_ne rfl; exact he₀.1 rfl;
          exact he₀.1 Sym2.eq_swap]
      have hw₁W : w₁ ∈ W := (notMem_left_iff_mem_right hG hBW hcard w₁).mp hw₁B
      exact (auxGraph G' B').mem_edgeSet.mpr ⟨hne_qB, q w₁,
        Set.disjoint_right.mp hBW'.disjoint ⟨w₁, hw₁W, rfl⟩,
        hadj_qB a w₁ hw₁W haw₁, hadj_qB b w₁ hw₁W hbw₁⟩
    have ih_res := ih G' hG' B' (q '' W) hBW' hcard' (q u.1) b₀' F' hcardF' hF'G' hacycF'
    let cs := contractStandardEquiv hG hBW u.2 v.2
    have hcard_cs : ((standardHeights G u.1).filter (fun f ↦ f u.1 = f v.1)).card =
        (standardHeights G' (q u.1)).card :=
      card_eq_of_subtype_equiv
        { toFun := fun f ↦ cs ⟨f.1, Finset.mem_filter.mp f.2⟩
          invFun := fun f' ↦ ⟨(cs.symm f').1, Finset.mem_filter.mpr (cs.symm f').2⟩
          left_inv := fun _ ↦ Subtype.ext (by ext x; rfl)
          right_inv := fun _ ↦ Subtype.ext (by
            ext z; induction z using Quot.ind with | _ x => rfl) }
    have hfilt_le : ((standardHeights G' (q u.1)).filter
        (fun f' ↦ F' ⊆ zeroEdgeSet (auxGraph G' B') (decimateHeight B' b₀' f'))).card ≤
        ((standardHeights G u.1).filter
          (fun f ↦ F ⊆ zeroEdgeSet (auxGraph G B) (decimateHeight B b₀ f))).card := by
      refine Finset.card_le_card_of_injOn (fun f' x ↦ f' (q x)) (fun f' hf' ↦ ?_)
        (fun _ _ _ _ h ↦ by ext z; induction z using Quot.ind with | _ x => exact congrFun h x)
      obtain ⟨hf'1, hf'2⟩ := Finset.mem_filter.mp hf'
      refine Finset.mem_filter.mpr ⟨(cs.symm ⟨f', hf'1⟩).2.1, fun e₀ he₀ ↦ ?_⟩
      induction e₀ using Sym2.inductionOn with | _ a b =>
      change s(a, b) ∈ zeroEdgeSet (auxGraph G B) (decimateHeight B b₀ (cs.symm ⟨f', hf'1⟩).1)
      rw [zeroEdgeSet_decimateHeight_iff hG hBW b₀
        ((mem_standardHeights_iff hG).mp (cs.symm ⟨f', hf'1⟩).2.1) a b]
      refine ⟨(auxGraph G B).mem_edgeSet.mp (hFG he₀), ?_⟩
      by_cases heq_uv : s(a, b) = s(u, v)
      · rw [Sym2.eq_iff] at heq_uv
        have hf_uv := (cs.symm ⟨f', hf'1⟩).2.2
        rcases heq_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hf_uv; exact hf_uv.symm]
      · exact ((zeroEdgeSet_decimateHeight_iff hG' hBW' b₀'
          ((mem_standardHeights_iff hG').mp hf'1) (qB a) (qB b)).mp
          (hf'2 (hF'eq ▸ Finset.mem_image.mpr
            ⟨s(a, b), Finset.mem_erase.mpr ⟨heq_uv, he₀⟩, Sym2.map_mk qB a b⟩))).2
    have hstep : (standardHeights G u.1).card ≤ 2 ^ (m + 1) * ((standardHeights G' (q u.1)).filter
        (fun f' ↦ F' ⊆ zeroEdgeSet (auxGraph G' B') (decimateHeight B' b₀' f'))).card := by
      rw [pow_succ', mul_assoc]
      exact hrefl.trans (hcard_cs ▸ Nat.mul_le_mul_left 2 ih_res)
    exact hstep.trans (Nat.mul_le_mul_left _ hfilt_le)

/-- Forest bound: for any forest `F ⊆ (auxGraph G B).edgeFinset`,
`(standardHeights G o).card ≤ 2 ^ F.card * |{f ∈ standardHeights G o | F ⊆ A_{g_B}}|`. -/
theorem pow_two_mul_card_forest_subset_zeroEdgeSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {B W : Set V} [Fintype B] [DecidableEq B]
    (hBW : G.IsBipartiteWith B W) (hcard : 2 ≤ Fintype.card V) (o : V) (b₀ : B)
    {F : Finset (Sym2 B)} [Fintype (auxGraph G B).edgeSet]
    (hFG : F ⊆ (auxGraph G B).edgeFinset) (hF : (edgeSubgraph F).IsAcyclic) :
    (standardHeights G o).card ≤
      2 ^ F.card *
        ((standardHeights G o).filter
          (fun f ↦ F ⊆ zeroEdgeSet (auxGraph G B) (decimateHeight B b₀ f))).card :=
  pow_two_mul_card_forest_subset_zeroEdgeSet_of_subset_edgeSet hG hBW hcard o b₀
    (by simpa [← Finset.coe_subset] using hFG) hF

end ReflectionForestBound

end Papers.arxiv_2609_19728

end
