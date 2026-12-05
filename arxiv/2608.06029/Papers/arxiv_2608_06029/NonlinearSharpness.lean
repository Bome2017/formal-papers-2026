module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia,
   "Ollivier--Ricci Idleness Functions and Edge-Connectivity of Hypergraphs"
   (arXiv metadata title: "Lin--Lu--Yau Curvature and Edge-Connectivity of Hypergraphs"),
   arXiv:2608.06029, https://arxiv.org/abs/2608.06029.
   Original paper copyright (c) 2026 Qing Xia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06029.Idleness
public import Papers.arxiv_2608_06029.NonlinearSharpnessFamily

import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Uniform Nonlinear Hypergraph Family: Curvature and Sharpness of Linearity

Establishes the `1`-Wasserstein transport bounds and exact bridge transport cost at idleness `1 / 2`
on the `r`-uniform nonlinear hypergraph family `\mathcal{H}_{r,t}` (`r ≥ 3`, `t ≥ 2`), proves
strictly positive Lin--Lu--Yau curvature under both the equal-edges (EE) and weighted-edges (WE)
random-walk models, and deduces the uniform nonlinear sharpness theorem showing that linearity
cannot be omitted in edge-connectivity rigidity.

## Main declarations

- `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_wassersteinDist1_half_lt_one_of_mem_A`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_wassersteinDist1_half_b_of_mem_A`:
  `1`-Wasserstein transport bounds within `A` and exact bridge transport cost at idleness `1 / 2`.
- `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_hasPosLLYCurvature`,
  `Papers.arxiv_2608_06029.nonlinearSharpnessHypergraph_pos_we_linLuYau`: strictly positive EE
  and WE Lin--Lu--Yau curvature across every strictly adjacent vertex pair.
- `Papers.arxiv_2608_06029.exists_uniform_nonlinear_sharpness`: uniform nonlinear sharpness
  existence theorem (`\lambda = \delta - t` with positive curvature and arbitrary gap `t ≥ 2`).

## Source correspondence

- `\label{eq:b-transport-cost}`,
  `\label{subsec:other-walks}` (`arXiv:2608.06029`):
  `nonlinearSharpnessHypergraph_wassersteinDist1_half_lt_one_of_mem_A`,
  `nonlinearSharpnessHypergraph_wassersteinDist1_half_b_of_mem_A`,
  `nonlinearSharpnessHypergraph_hasPosLLYCurvature`,
  `nonlinearSharpnessHypergraph_pos_we_linLuYau`, `exists_uniform_nonlinear_sharpness`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Hypergraph ENNReal NNReal BigOperators

namespace Papers.arxiv_2608_06029

section AdjacencyAndDiscreteTransport

private lemma hAdj_of_mem_A {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t)
    {x y : NonlinearSharpnessVert r t}
    (hx : x ∈ nonlinearSharpnessA r t) (hy : y ∈ nonlinearSharpnessA r t) (hxy : x ≠ y) :
    HAdj (nonlinearSharpnessHypergraph r t) x y := by
  let S : Set (Set (NonlinearSharpnessVert r t)) :=
    {e | e ⊆ nonlinearSharpnessA r t ∧ e.ncard = r ∧ ({x, y} : Set _) ⊆ e}
  have hScard : 0 < S.ncard := by
    rw [nonlinearSharpness_ncard_subsets_containing (Set.pair_subset hx hy) r
        (by rw [Set.ncard_pair hxy]; omega),
      nonlinearSharpness_ncard_A, Set.ncard_pair hxy]
    have hL := nonlinearSharpness_choose_L_ge_sub_two hr ht
    have hb := (nonlinearSharpness_mul_sub_one_bounds hr ht).2.2
    omega
  obtain ⟨e, heA, hecard, hxye⟩ := (Set.ncard_pos (Set.toFinite S)).mp hScard
  refine ⟨hxy, ⟨e, ?_, hxye (Set.mem_insert _ _), hxye (Set.mem_insert_of_mem _ rfl)⟩⟩
  rw [nonlinearSharpnessHypergraph_edgeSet]
  exact Or.inl (Or.inl (Or.inl ⟨heA, hecard⟩))

private lemma hAdj_b_of_mem_A {r t : ℕ} {x : NonlinearSharpnessVert r t}
    (hx : x ∈ nonlinearSharpnessA r t) :
    HAdj (nonlinearSharpnessHypergraph r t) (nonlinearSharpnessB r t) x := by
  obtain ⟨⟨i, j⟩, rfl⟩ := hx
  have hne : nonlinearSharpnessB r t ≠ Sum.inl (i, j) := by simp [nonlinearSharpnessB_def]
  refine ⟨hne, ?_⟩
  refine ⟨{nonlinearSharpnessB r t} ∪ nonlinearSharpnessBlockA r t i, ?_,
    Or.inl rfl, Or.inr ⟨j, rfl⟩⟩
  rw [nonlinearSharpnessHypergraph_edgeSet]
  exact Or.inl (Or.inr ⟨i, rfl⟩)

private lemma not_hAdj_A_C {r t : ℕ} {x y : NonlinearSharpnessVert r t}
    (hx : x ∈ nonlinearSharpnessA r t) (hy : y ∈ nonlinearSharpnessC r t) :
    ¬ HAdj (nonlinearSharpnessHypergraph r t) x y := by
  rintro ⟨_, e, he, hxe, hye⟩
  rw [nonlinearSharpnessHypergraph_edgeSet] at he
  rcases he with ((⟨heA, _⟩ | ⟨heC, _⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact Set.disjoint_left.mp (nonlinearSharpness_disjoint_A_C r t) (heA hye) hy
  · exact Set.disjoint_left.mp (nonlinearSharpness_disjoint_A_C r t) hx (heC hxe)
  · rcases hye with rfl | hyA
    · exact nonlinearSharpness_notMem_C_b r t hy
    · exact Set.disjoint_left.mp (nonlinearSharpness_disjoint_A_C r t)
        (nonlinearSharpness_blockA_subset_A r t i hyA) hy
  · rcases hxe with rfl | hxC
    · exact nonlinearSharpness_notMem_A_b r t hx
    · exact Set.disjoint_left.mp (nonlinearSharpness_disjoint_A_C r t) hx
        (nonlinearSharpness_blockC_subset_C r t i hxC)

private lemma hAdj_swapAC_iff {r t : ℕ} {x y : NonlinearSharpnessVert r t} :
    HAdj (nonlinearSharpnessHypergraph r t)
        (nonlinearSharpnessSwapAC r t x) (nonlinearSharpnessSwapAC r t y) ↔
      HAdj (nonlinearSharpnessHypergraph r t) x y := by
  have key : ∀ {u v : NonlinearSharpnessVert r t},
      HAdj (nonlinearSharpnessHypergraph r t) u v →
      HAdj (nonlinearSharpnessHypergraph r t)
        (nonlinearSharpnessSwapAC r t u) (nonlinearSharpnessSwapAC r t v) := by
    rintro u v ⟨huv, e, he, hue, hve⟩
    exact ⟨(nonlinearSharpnessSwapAC r t).injective.ne huv,
      ⟨nonlinearSharpnessSwapAC r t '' e,
        nonlinearSharpness_image_swapAC_mem_edgeSet_iff.mpr he,
        ⟨u, hue, rfl⟩, ⟨v, hve, rfl⟩⟩⟩
  exact ⟨fun h ↦ by simpa using key h, key⟩

private lemma hAdj_b_of_mem_C {r t : ℕ} {x : NonlinearSharpnessVert r t}
    (hx : x ∈ nonlinearSharpnessC r t) :
    HAdj (nonlinearSharpnessHypergraph r t) (nonlinearSharpnessB r t) x := by
  obtain ⟨p, rfl⟩ := hx
  exact hAdj_swapAC_iff.mp (hAdj_b_of_mem_A (r := r) (t := t) (x := Sum.inl p) ⟨p, rfl⟩)

private lemma dist_eq_one_of_mem_A_or_b {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t)
    {u v : NonlinearSharpnessVert r t}
    (hu : u ∈ nonlinearSharpnessA r t ∨ u = nonlinearSharpnessB r t)
    (hv : v ∈ nonlinearSharpnessA r t ∨ v = nonlinearSharpnessB r t) (huv : u ≠ v) :
    (nonlinearSharpnessHypergraph r t).dist u v = 1 := by
  apply HAdj.dist_eq_one
  rcases hu with huA | rfl <;> rcases hv with hvA | rfl
  · exact hAdj_of_mem_A hr ht huA hvA huv
  · exact (hAdj_b_of_mem_A huA).symm
  · exact hAdj_b_of_mem_A hvA
  · exact False.elim (huv rfl)

private lemma dist_C_A_eq_two {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t)
    {u v : NonlinearSharpnessVert r t}
    (hu : u ∈ nonlinearSharpnessC r t) (hv : v ∈ nonlinearSharpnessA r t) :
    (nonlinearSharpnessHypergraph r t).dist u v = 2 := by
  have hc := nonlinearSharpnessHypergraph_isConnected hr ht
  have hub := (hAdj_b_of_mem_C hu).symm
  have hbv := hAdj_b_of_mem_A hv
  have hle2 : (nonlinearSharpnessHypergraph r t).dist u v ≤ 2 := by
    calc (nonlinearSharpnessHypergraph r t).dist u v
        ≤ (nonlinearSharpnessHypergraph r t).dist u (nonlinearSharpnessB r t) +
            (nonlinearSharpnessHypergraph r t).dist (nonlinearSharpnessB r t) v :=
          hc.dist_triangle (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
      _ = 1 + 1 := by rw [hub.dist_eq_one, hbv.dist_eq_one]
  have hne0 : (nonlinearSharpnessHypergraph r t).dist u v ≠ 0 := by
    rw [ne_eq, hc.dist_eq_zero_iff (Set.mem_univ _) (Set.mem_univ _)]
    exact fun h ↦ Set.disjoint_left.mp (nonlinearSharpness_disjoint_A_C r t) hv (h ▸ hu)
  have hne1 : (nonlinearSharpnessHypergraph r t).dist u v ≠ 1 := by
    rw [ne_eq, Hypergraph.dist_eq_one_iff]
    exact fun h ↦ not_hAdj_A_C hv hu (HAdj.symm h)
  omega

private lemma exists_maxDiag_discreteCoupling {ι : Type*} [Fintype ι]
    {p q : ι → ℝ} (hp : MeasureTheory.IsWeightVec p) (hq : MeasureTheory.IsWeightVec q) :
    ∃ W : ι → ι → ℝ, MeasureTheory.IsDiscreteCoupling p q W ∧
      ∀ i : ι, W i i = min (p i) (q i) := by
  classical
  let m : ι → ℝ := fun i ↦ min (p i) (q i)
  let rp : ι → ℝ := fun i ↦ p i - m i
  let rq : ι → ℝ := fun j ↦ q j - m j
  let S : ℝ := ∑ k : ι, rp k
  have hrp_nn : ∀ i, 0 ≤ rp i := fun i ↦ sub_nonneg.mpr (min_le_left _ _)
  have hrq_nn : ∀ j, 0 ≤ rq j := fun j ↦ sub_nonneg.mpr (min_le_right _ _)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hrp_nn k
  have hsum_rp : S = 1 - ∑ k : ι, m k := by
    dsimp only [S, rp]; rw [Finset.sum_sub_distrib, hp.sum_eq_one]
  have hsum_rq : (∑ k : ι, rq k) = S := by
    dsimp only [rq]; rw [Finset.sum_sub_distrib, hq.sum_eq_one, hsum_rp]
  by_cases hS0 : S = 0
  · have hrp0 : ∀ i, rp i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hrp_nn k)).mp hS0 i (Finset.mem_univ i)
    have hrq0 : ∀ j, rq j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hrq_nn k)).mp (hsum_rq.trans hS0) j
        (Finset.mem_univ j)
    refine ⟨fun i j ↦ if i = j then m i else 0,
      ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩, fun i ↦ by simp [m]⟩
    · dsimp only; split_ifs
      · exact le_min (hp.nonneg i) (hq.nonneg i)
      · exact le_rfl
    · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; linarith [hrp0 i]
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; linarith [hrq0 j]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    let W : ι → ι → ℝ := fun i j ↦ (if i = j then m i else 0) + rp i * rq j / S
    have hprod0 : ∀ i, rp i * rq i = 0 := fun i ↦ by
      rcases le_total (p i) (q i) with hle | hle
      · have : rp i = 0 := by dsimp only [rp, m]; rw [min_eq_left hle, sub_self]
        rw [this, zero_mul]
      · have : rq i = 0 := by dsimp only [rq, m]; rw [min_eq_right hle, sub_self]
        rw [this, mul_zero]
    refine ⟨W, ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩, fun i ↦ ?_⟩
    · dsimp only [W]
      refine add_nonneg ?_ (div_nonneg (mul_nonneg (hrp_nn i) (hrq_nn j)) hS_nn)
      split_ifs
      · exact le_min (hp.nonneg i) (hq.nonneg i)
      · exact le_rfl
    · dsimp only [W]; rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, div_eq_mul_inv,
        ← Finset.sum_mul, ← Finset.mul_sum, hsum_rq]
      have hc : rp i * S * S⁻¹ = rp i := by field_simp [hS_pos.ne']
      rw [hc]; dsimp only [rp]; ring
    · dsimp only [W]; rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, div_eq_mul_inv,
        ← Finset.sum_mul]
      have hc : S * rq j * S⁻¹ = rq j := by field_simp [hS_pos.ne']
      have hS_def : (∑ k : ι, rp k) = S := rfl
      rw [hS_def, hc]; dsimp only [rq]; ring
    · dsimp only [W, m]; rw [ite_eq_left rfl, hprod0 i, zero_div, add_zero]

private noncomputable def vertToMetric (r t : ℕ) :
    NonlinearSharpnessVert r t → HypergraphMetric (nonlinearSharpnessHypergraph r t) :=
  fun z ↦ toHypergraphMetric (nonlinearSharpnessHypergraph r t) ⟨z, Set.mem_univ z⟩

private lemma lazyEEMeasure_eq_finiteProbMeasure (r t : ℕ) (α : ℝ)
    (u : NonlinearSharpnessVert r t) :
    lazyEEMeasure (nonlinearSharpnessHypergraph r t) α u =
      MeasureTheory.finiteProbMeasure (vertToMetric r t)
        (fun z ↦ lazyStepWeight (eeStepProb (nonlinearSharpnessHypergraph r t)) α u z) := by
  let H := nonlinearSharpnessHypergraph r t
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  rw [lazyEEMeasure_def, lazyWalkMeasure_def, Measure.sum_fintype,
    MeasureTheory.finiteProbMeasure_def]
  let e : NonlinearSharpnessVert r t ≃ V(H) :=
    ⟨fun z ↦ ⟨z, Set.mem_univ z⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩
  exact (e.sum_comp (fun z : V(H) ↦
    ENNReal.ofReal (lazyStepWeight (eeStepProb H) α u z.1) •
      Measure.dirac (toHypergraphMetric H z))).symm

private lemma isWeightVec_lazyEE_half {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t)
    (u : NonlinearSharpnessVert r t) :
    MeasureTheory.IsWeightVec
      (fun z ↦ lazyStepWeight (eeStepProb (nonlinearSharpnessHypergraph r t)) (1 / 2) u z) := by
  let H := nonlinearSharpnessHypergraph r t
  have hLF := nonlinearSharpnessHypergraph_isLocallyFinite r t
  have hFL := isFiniteLoopless_of_isUniform
    (nonlinearSharpnessHypergraph_isUniform (r := r) (t := t) (by omega)) (by omega)
  have hP := isNeighborStepKernel_eeStepProb hLF hFL
  have hniso : ¬ H.IsIsolated u := by
    rcases nonlinearSharpness_vert_trichotomy u with huA | huC | rfl
    · exact (hAdj_b_of_mem_A huA).symm.not_isIsolated_left
    · exact (hAdj_b_of_mem_C huC).symm.not_isIsolated_left
    · let a₀ : NonlinearSharpnessVert r t := Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩)
      exact (hAdj_b_of_mem_A (x := a₀) ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), rfl⟩).not_isIsolated_left
  obtain ⟨hnn, _, _⟩ := (isNeighborStepKernel_def H _).mp hP u (Set.mem_univ u) hniso
  have hnnW : ∀ z, 0 ≤ lazyStepWeight (eeStepProb H) (1 / 2) u z := fun z ↦ by
    rw [lazyStepWeight_def]; dsimp only; split_ifs
    · norm_num
    · exact mul_nonneg (by norm_num) (hnn z)
  refine ⟨hnnW, ?_⟩
  have hprob := isProbabilityMeasure_lazyWalkMeasure hLF hFL hP (α := (1 / 2 : ℝ))
    ⟨by norm_num, by norm_num⟩ (Set.mem_univ u) hniso
  have huniv : lazyEEMeasure H (1 / 2) u Set.univ = 1 := @measure_univ _ _ _ hprob
  rw [lazyEEMeasure_eq_finiteProbMeasure,
    MeasureTheory.finiteProbMeasure_apply _ _ MeasurableSet.univ] at huniv
  simp only [Set.indicator_univ, Pi.one_apply, mul_one] at huniv
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hnnW z)] at huniv
  exact ENNReal.ofReal_eq_one.mp huniv

private lemma wassersteinDist1_half_le_of_isDiscreteCoupling {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t)
    (u v : NonlinearSharpnessVert r t) {W : NonlinearSharpnessVert r t →
      NonlinearSharpnessVert r t → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling
      (fun z ↦ lazyStepWeight (eeStepProb (nonlinearSharpnessHypergraph r t)) (1 / 2) u z)
      (fun z ↦ lazyStepWeight (eeStepProb (nonlinearSharpnessHypergraph r t)) (1 / 2) v z) W) :
    wassersteinDist1 (nonlinearSharpnessHypergraph r t)
      (lazyEEMeasure (nonlinearSharpnessHypergraph r t) (1 / 2) u)
      (lazyEEMeasure (nonlinearSharpnessHypergraph r t) (1 / 2) v) ≤
      ∑ i : NonlinearSharpnessVert r t, ∑ j : NonlinearSharpnessVert r t,
        W i j * ((nonlinearSharpnessHypergraph r t).dist i j : ℝ) := by
  let H := nonlinearSharpnessHypergraph r t
  have hc := nonlinearSharpnessHypergraph_isConnected hr ht
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    (p := 1) one_ne_zero ENNReal.one_ne_top (vertToMetric r t) (vertToMetric r t) hW
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  rw [← lazyEEMeasure_eq_finiteProbMeasure, ← lazyEEMeasure_eq_finiteProbMeasure,
    ← wassersteinEDist1_def] at hle
  have hsum_eq :
      (∑ i : NonlinearSharpnessVert r t, ∑ j : NonlinearSharpnessVert r t,
        ENNReal.ofReal (W i j) * edist (vertToMetric r t i) (vertToMetric r t j)) =
      ENNReal.ofReal (∑ i : NonlinearSharpnessVert r t, ∑ j : NonlinearSharpnessVert r t,
        W i j * (H.dist i j : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hW.nonneg i j) (Nat.cast_nonneg _))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hW.nonneg i j) (Nat.cast_nonneg _))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vertToMetric, vertToMetric, edist_toHypergraphMetric,
      hc.edist_eq_coe_dist (Set.mem_univ i) (Set.mem_univ j), ENat.toENNReal_coe,
      ← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (hW.nonneg i j)]
  rw [hsum_eq] at hle
  rw [wassersteinDist1_def]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hW.nonneg i j) (Nat.cast_nonneg _))] at hreal

private lemma eeStepProb_uniform_eq {r t : ℕ} (hr : 2 ≤ r)
    (u z : NonlinearSharpnessVert r t) :
    eeStepProb (nonlinearSharpnessHypergraph r t) u z =
      let _ := Classical.propDecidable
      if HAdj (nonlinearSharpnessHypergraph r t) u z then
        (codegree (nonlinearSharpnessHypergraph r t) u z : ℝ) /
          (((nonlinearSharpnessHypergraph r t).degree u : ℝ) * ((r - 1 : ℕ) : ℝ))
      else 0 := by
  classical
  let H := nonlinearSharpnessHypergraph r t
  have hu := nonlinearSharpnessHypergraph_isUniform (r := r) (t := t) (by omega)
  rw [eeStepProb_def]; dsimp only
  by_cases hadj : HAdj H u z
  · rw [ite_eq_left hadj, ite_eq_left hadj]
    have hfco : {e ∈ E(H) | u ∈ e ∧ z ∈ e}.Finite := Set.toFinite _
    rw [finsum_mem_eq_finite_toFinset_sum _ hfco]
    have hc : ∀ e ∈ hfco.toFinset, ((e.ncard - 1 : ℕ) : ℝ)⁻¹ = ((r - 1 : ℕ) : ℝ)⁻¹ :=
      fun e he ↦ by rw [hu.ncard_eq ((Set.Finite.mem_toFinset hfco).mp he).1]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hfco, ← codegree_def]; ring
  · rw [ite_eq_right hadj, ite_eq_right hadj]

private lemma codegree_b_of_mem_A {r t : ℕ} {z : NonlinearSharpnessVert r t}
    (hz : z ∈ nonlinearSharpnessA r t) :
    codegree (nonlinearSharpnessHypergraph r t) (nonlinearSharpnessB r t) z = 1 := by
  obtain ⟨⟨i, j⟩, rfl⟩ := hz
  let b := nonlinearSharpnessB r t
  let e₀ := {b} ∪ nonlinearSharpnessBlockA r t i
  have hset : {e ∈ E(nonlinearSharpnessHypergraph r t) | b ∈ e ∧ Sum.inl (i, j) ∈ e} = {e₀} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, nonlinearSharpnessHypergraph_edgeSet]
    refine ⟨?_, fun h ↦ h ▸ ⟨Or.inl (Or.inr ⟨i, rfl⟩), Or.inl rfl, Or.inr ⟨j, rfl⟩⟩⟩
    rintro ⟨((⟨heA, _⟩ | ⟨heC, _⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩, hbe, hze⟩
    · exact False.elim (nonlinearSharpness_notMem_A_b r t (heA hbe))
    · exact False.elim (nonlinearSharpness_notMem_C_b r t (heC hbe))
    · rcases hze with hzb | hzk
      · exact nomatch hzb
      · obtain rfl : i = k := nonlinearSharpness_inl_mem_blockA_iff.mp hzk; rfl
    · rcases hze with hzb | ⟨_, h⟩
      · exact nomatch hzb
      · exact nomatch h
  rw [codegree_def, hset, Set.ncard_singleton]

private lemma codegree_swapAC (r t : ℕ) (u z : NonlinearSharpnessVert r t) :
    codegree (nonlinearSharpnessHypergraph r t)
        (nonlinearSharpnessSwapAC r t u) (nonlinearSharpnessSwapAC r t z) =
      codegree (nonlinearSharpnessHypergraph r t) u z := by
  let H := nonlinearSharpnessHypergraph r t
  have himg : Set.image (nonlinearSharpnessSwapAC r t) '' {e ∈ E(H) | u ∈ e ∧ z ∈ e} =
      {f ∈ E(H) | nonlinearSharpnessSwapAC r t u ∈ f ∧
        nonlinearSharpnessSwapAC r t z ∈ f} := by
    ext f; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨e, ⟨he, hue, hze⟩, hf⟩ ↦ hf ▸
        ⟨nonlinearSharpness_image_swapAC_mem_edgeSet_iff.mpr he, ⟨u, hue, rfl⟩, ⟨z, hze, rfl⟩⟩,
      fun ⟨hf, huf, hzf⟩ ↦ ⟨nonlinearSharpnessSwapAC r t '' f,
        ⟨nonlinearSharpness_image_swapAC_mem_edgeSet_iff.mpr hf,
        ⟨nonlinearSharpnessSwapAC r t u, huf, nonlinearSharpnessSwapAC_apply_self r t u⟩,
        ⟨nonlinearSharpnessSwapAC r t z, hzf, nonlinearSharpnessSwapAC_apply_self r t z⟩⟩, ?_⟩⟩
    rw [Set.image_image,
      show (fun y ↦ nonlinearSharpnessSwapAC r t (nonlinearSharpnessSwapAC r t y)) = id from
        funext (nonlinearSharpnessSwapAC_apply_self r t), Set.image_id]
  rw [codegree_def, codegree_def, ← himg,
    Set.ncard_image_of_injective _
      (Set.image_injective.mpr (nonlinearSharpnessSwapAC r t).injective)]

private lemma codegree_b_of_mem_C {r t : ℕ} {z : NonlinearSharpnessVert r t}
    (hz : z ∈ nonlinearSharpnessC r t) :
    codegree (nonlinearSharpnessHypergraph r t) (nonlinearSharpnessB r t) z = 1 := by
  obtain ⟨p, rfl⟩ := hz
  have h := codegree_b_of_mem_A (r := r) (t := t) (z := Sum.inl p) ⟨p, rfl⟩
  rwa [← codegree_swapAC r t, nonlinearSharpnessSwapAC_b] at h

private lemma eeStepProb_swapAC {r t : ℕ} (hr : 2 ≤ r)
    (u z : NonlinearSharpnessVert r t) :
    eeStepProb (nonlinearSharpnessHypergraph r t)
        (nonlinearSharpnessSwapAC r t u) (nonlinearSharpnessSwapAC r t z) =
      eeStepProb (nonlinearSharpnessHypergraph r t) u z := by
  classical
  rw [eeStepProb_uniform_eq hr, eeStepProb_uniform_eq hr]; dsimp only
  by_cases hadj : HAdj (nonlinearSharpnessHypergraph r t) u z
  · have hadj' := hAdj_swapAC_iff.mpr hadj
    rw [ite_eq_left hadj', ite_eq_left hadj, codegree_swapAC,
      nonlinearSharpnessHypergraph_degree_swapAC]
  · have hadj' : ¬ HAdj (nonlinearSharpnessHypergraph r t)
        (nonlinearSharpnessSwapAC r t u) (nonlinearSharpnessSwapAC r t z) :=
      fun h ↦ hadj (hAdj_swapAC_iff.mp h)
    rw [ite_eq_right hadj', ite_eq_right hadj]

private lemma wassersteinDist1_comm_nonlinear (r t : ℕ)
    (μ ν : Measure (HypergraphMetric (nonlinearSharpnessHypergraph r t))) :
    wassersteinDist1 (nonlinearSharpnessHypergraph r t) μ ν =
      wassersteinDist1 (nonlinearSharpnessHypergraph r t) ν μ := by
  let H := nonlinearSharpnessHypergraph r t
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  rw [wassersteinDist1_def, wassersteinDist1_def, wassersteinEDist1_def, wassersteinEDist1_def,
    TauCeti.wassersteinEDist_comm Measurable.of_discrete]

private lemma wassersteinDist1_lazyEE_swapAC {r t : ℕ} (hr : 2 ≤ r) (α : ℝ)
    (x y : NonlinearSharpnessVert r t) :
    wassersteinDist1 (nonlinearSharpnessHypergraph r t)
      (lazyEEMeasure (nonlinearSharpnessHypergraph r t) α (nonlinearSharpnessSwapAC r t x))
      (lazyEEMeasure (nonlinearSharpnessHypergraph r t) α (nonlinearSharpnessSwapAC r t y)) =
    wassersteinDist1 (nonlinearSharpnessHypergraph r t)
      (lazyEEMeasure (nonlinearSharpnessHypergraph r t) α x)
      (lazyEEMeasure (nonlinearSharpnessHypergraph r t) α y) := by
  let H := nonlinearSharpnessHypergraph r t
  let eV : V(H) ≃ V(H) :=
    { toFun := fun v ↦ ⟨nonlinearSharpnessSwapAC r t v.1, Set.mem_univ _⟩
      invFun := fun v ↦ ⟨nonlinearSharpnessSwapAC r t v.1, Set.mem_univ _⟩
      left_inv := fun v ↦ Subtype.ext (nonlinearSharpnessSwapAC_apply_self r t v.1)
      right_inv := fun v ↦ Subtype.ext (nonlinearSharpnessSwapAC_apply_self r t v.1) }
  have hmap_eV : ∀ e : Set (NonlinearSharpnessVert r t),
      Hypergraph.mapSet eV e = nonlinearSharpnessSwapAC r t '' e := fun e ↦ by
    ext w
    rw [Hypergraph.mem_mapSet_iff, Set.mem_image]
    exact ⟨fun ⟨v, hv, hvw⟩ ↦ ⟨v.1, hv, hvw⟩, fun ⟨v, hv, hvw⟩ ↦ ⟨⟨v, Set.mem_univ v⟩, hv, hvw⟩⟩
  have hsymm_eV : eV.symm = eV := rfl
  let isoH : H.Iso H := Hypergraph.Iso.ofBijectiveEdges eV
    (fun e he ↦ by rw [hmap_eV]; exact nonlinearSharpness_image_swapAC_mem_edgeSet_iff.mpr he)
    (fun e he ↦ by
      rw [hsymm_eV, hmap_eV]; exact nonlinearSharpness_image_swapAC_mem_edgeSet_iff.mpr he)
  let φ : HypergraphMetric H → HypergraphMetric H :=
    fun z ↦ toHypergraphMetric H (isoH.toEquiv (ofHypergraphMetric H z))
  have hm : MeasurableEmbedding φ :=
    { injective := fun a b hab ↦ (ofHypergraphMetric H).injective
        (isoH.toEquiv.injective ((toHypergraphMetric H).injective hab))
      measurable := Measurable.of_discrete
      measurableSet_image' := fun _ _ ↦ MeasurableSet.of_discrete }
  have hiso : Isometry φ := fun a b ↦ by
    dsimp only [φ]
    rw [edist_toHypergraphMetric, ← toHypergraphMetric_ofHypergraphMetric H a,
      ← toHypergraphMetric_ofHypergraphMetric H b, edist_toHypergraphMetric,
      ofHypergraphMetric_toHypergraphMetric, ofHypergraphMetric_toHypergraphMetric,
      isoH.edist_eq]
  have hmap_meas : ∀ u : NonlinearSharpnessVert r t,
      (lazyEEMeasure H α u).map φ = lazyEEMeasure H α (nonlinearSharpnessSwapAC r t u) := by
    intro u
    rw [lazyEEMeasure_eq_finiteProbMeasure, lazyEEMeasure_eq_finiteProbMeasure,
      MeasureTheory.map_finiteProbMeasure _ _ Measurable.of_discrete,
      MeasureTheory.finiteProbMeasure_def, MeasureTheory.finiteProbMeasure_def]
    refine (Finset.sum_congr rfl fun z _ ↦ ?_).trans
      ((nonlinearSharpnessSwapAC r t).sum_comp (fun z : NonlinearSharpnessVert r t ↦
        ENNReal.ofReal (lazyStepWeight (eeStepProb H) α (nonlinearSharpnessSwapAC r t u) z) •
          Measure.dirac (vertToMetric r t z)))
    have hwt : lazyStepWeight (eeStepProb H) α u z =
        lazyStepWeight (eeStepProb H) α
          (nonlinearSharpnessSwapAC r t u) (nonlinearSharpnessSwapAC r t z) := by
      rw [lazyStepWeight_def, lazyStepWeight_def]; dsimp only
      by_cases hzu : z = u
      · subst hzu; simp
      · rw [ite_eq_right hzu, ite_eq_right ((nonlinearSharpnessSwapAC r t).injective.ne hzu),
          eeStepProb_swapAC hr]
    have hpt : (φ ∘ vertToMetric r t) z = vertToMetric r t (nonlinearSharpnessSwapAC r t z) := by
      dsimp only [Function.comp_apply, φ, vertToMetric, isoH, H]
      rw [ofHypergraphMetric_toHypergraphMetric, Hypergraph.Iso.ofBijectiveEdges_toEquiv]
      rfl
    rw [hwt, hpt]
  rw [wassersteinDist1_def, wassersteinDist1_def, wassersteinEDist1_def, wassersteinEDist1_def,
    ← hmap_meas x, ← hmap_meas y, TauCeti.wassersteinEDist_map_eq hm hiso]

end AdjacencyAndDiscreteTransport

section Curvature

/-- Case 1 transport bound: for distinct `x, y ∈ A` in `\mathcal{H}_{r,t}` (`3 ≤ r`, `2 ≤ t`),
`W₁(\mu_x^{1/2}, \mu_y^{1/2}) < 1`. -/
theorem nonlinearSharpnessHypergraph_wassersteinDist1_half_lt_one_of_mem_A
    {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t)
    {x y : NonlinearSharpnessVert r t}
    (hx : x ∈ nonlinearSharpnessA r t) (hy : y ∈ nonlinearSharpnessA r t) (hxy : x ≠ y) :
    wassersteinDist1 (nonlinearSharpnessHypergraph r t)
      (lazyEEMeasure (nonlinearSharpnessHypergraph r t) (1 / 2) x)
      (lazyEEMeasure (nonlinearSharpnessHypergraph r t) (1 / 2) y) < 1 := by
  let H := nonlinearSharpnessHypergraph r t
  let px := fun z ↦ lazyStepWeight (eeStepProb H) (1 / 2) x z
  let py := fun z ↦ lazyStepWeight (eeStepProb H) (1 / 2) y z
  have hpx := isWeightVec_lazyEE_half hr ht x
  have hpy := isWeightVec_lazyEE_half hr ht y
  obtain ⟨W, hW, hW_diag⟩ := exists_maxDiag_discreteCoupling hpx hpy
  have hzero_C : ∀ {u z : NonlinearSharpnessVert r t},
      u ∈ nonlinearSharpnessA r t → z ∈ nonlinearSharpnessC r t →
      lazyStepWeight (eeStepProb H) (1 / 2) u z = 0 := by
    intro u z hu hz
    have hzu : z ≠ u := fun h ↦
      Set.disjoint_left.mp (nonlinearSharpness_disjoint_A_C r t) hu (h ▸ hz)
    rw [lazyStepWeight_def, eeStepProb_def]; dsimp only
    rw [ite_eq_right hzu, ite_eq_right (not_hAdj_A_C hu hz), mul_zero]
  have hterm : ∀ i j : NonlinearSharpnessVert r t,
      W i j * (H.dist i j : ℝ) = if i = j then 0 else W i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij]
      rcases nonlinearSharpness_vert_trichotomy i with hiA | hiC | rfl
      · rcases nonlinearSharpness_vert_trichotomy j with hjA | hjC | rfl
        · rw [dist_eq_one_of_mem_A_or_b hr ht (Or.inl hiA) (Or.inl hjA) hij, Nat.cast_one, mul_one]
        · rw [le_antisymm ((hW.le_right i j).trans_eq (hzero_C hy hjC)) (hW.nonneg i j), zero_mul]
        · rw [dist_eq_one_of_mem_A_or_b hr ht (Or.inl hiA) (Or.inr rfl) hij, Nat.cast_one, mul_one]
      · rw [le_antisymm ((hW.le_left i j).trans_eq (hzero_C hx hiC)) (hW.nonneg i j), zero_mul]
      · rcases nonlinearSharpness_vert_trichotomy j with hjA | hjC | rfl
        · rw [dist_eq_one_of_mem_A_or_b hr ht (Or.inr rfl) (Or.inl hjA) hij, Nat.cast_one, mul_one]
        · rw [le_antisymm ((hW.le_right _ j).trans_eq (hzero_C hy hjC)) (hW.nonneg _ j), zero_mul]
        · exact False.elim (hij rfl)
  have hsum_cost : (∑ i, ∑ j, W i j * (H.dist i j : ℝ)) = 1 - ∑ i, W i i := by
    have hrow : ∀ i, (∑ j, W i j * (H.dist i j : ℝ)) = px i - W i i := fun i ↦ by
      simp_rw [hterm i]
      have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ W i j) (Finset.mem_univ i)
      rw [hW.sum_snd i] at hsplit
      have herase : (∑ j, if i = j then (0 : ℝ) else W i j) =
          ∑ j ∈ Finset.univ.erase i, W i j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj).symm
      rw [herase]; linarith
    simp_rw [hrow]; rw [Finset.sum_sub_distrib, hpx.sum_eq_one]
  have hpx_pos : 0 < px x := by dsimp only [px]; rw [lazyStepWeight_def]; simp
  have hpy_pos : 0 < py x := by
    have hadj : HAdj H y x := hAdj_of_mem_A hr ht hy hx hxy.symm
    dsimp only [py]; rw [lazyStepWeight_def]; dsimp only
    rw [ite_eq_right hxy, eeStepProb_uniform_eq (by omega)]; dsimp only; rw [ite_eq_left hadj]
    have hco_pos : 0 < codegree H y x := by
      obtain ⟨e, he, hye, hxe⟩ := hadj.2
      exact (codegree_def H y x).symm ▸ (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, he, hye, hxe⟩
    have hdeg_pos : 0 < H.degree y :=
      hadj.degree_pos_left (nonlinearSharpnessHypergraph_isLocallyFinite r t)
    have hr1_pos : 0 < r - 1 := by omega
    positivity
  have hdiag_pos : 0 < ∑ i, W i i := lt_of_lt_of_le
    (by rw [hW_diag x]; exact lt_min hpx_pos hpy_pos)
    (Finset.single_le_sum (fun i _ ↦ hW.nonneg i i) (Finset.mem_univ x))
  calc wassersteinDist1 H (lazyEEMeasure H (1 / 2) x) (lazyEEMeasure H (1 / 2) y)
      ≤ ∑ i, ∑ j, W i j * (H.dist i j : ℝ) :=
        wassersteinDist1_half_le_of_isDiscreteCoupling hr ht x y hW
    _ = 1 - ∑ i, W i i := hsum_cost
    _ < 1 := by linarith

/-- Case 2 exact bridge transport cost (`3 ≤ r`, `2 ≤ t`, `x ∈ A`):
`W₁(\mu_b^{1/2}, \mu_x^{1/2}) = 1 - 1 / (2 (\binom{t (r - 1) - 1}{r - 1} + 1) (r - 1))`. -/
theorem nonlinearSharpnessHypergraph_wassersteinDist1_half_b_of_mem_A
    {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t)
    {x : NonlinearSharpnessVert r t} (hx : x ∈ nonlinearSharpnessA r t) :
    wassersteinDist1 (nonlinearSharpnessHypergraph r t)
      (lazyEEMeasure (nonlinearSharpnessHypergraph r t) (1 / 2) (nonlinearSharpnessB r t))
      (lazyEEMeasure (nonlinearSharpnessHypergraph r t) (1 / 2) x) =
      1 - 1 / (2 * (((t * (r - 1) - 1).choose (r - 1) + 1 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
  let H := nonlinearSharpnessHypergraph r t
  let b := nonlinearSharpnessB r t
  let D : ℕ := (t * (r - 1) - 1).choose (r - 1)
  let L : ℕ := (t * (r - 1) - 2).choose (r - 2)
  let n : ℕ := t * (r - 1)
  let pb := fun z ↦ lazyStepWeight (eeStepProb H) (1 / 2) b z
  let px := fun z ↦ lazyStepWeight (eeStepProb H) (1 / 2) x z
  have hpb := isWeightVec_lazyEE_half hr ht b
  have hpx := isWeightVec_lazyEE_half hr ht x
  have hbounds := nonlinearSharpness_mul_sub_one_bounds hr ht
  have hn_ge4 : 4 ≤ n := by dsimp only [n]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hD_ge1 : 1 ≤ D := by
    have := nonlinearSharpness_choose_D_ge_sub_one hr ht; dsimp only [D]; omega
  have hL_pos : 0 < L := by
    have := nonlinearSharpness_choose_L_ge_sub_two hr ht; dsimp only [L]; omega
  have hpb_b : pb b = 1 / 2 := by dsimp only [pb]; rw [lazyStepWeight_def]; simp
  have hpb_AC : ∀ {z : NonlinearSharpnessVert r t},
      z ∈ nonlinearSharpnessA r t ∪ nonlinearSharpnessC r t → pb z = 1 / (4 * (n : ℝ)) := by
    intro z hz
    have hzb : z ≠ b := by
      rintro rfl
      rcases hz with hzA | hzC
      · exact nonlinearSharpness_notMem_A_b r t hzA
      · exact nonlinearSharpness_notMem_C_b r t hzC
    have hadj : HAdj H b z := hz.elim hAdj_b_of_mem_A hAdj_b_of_mem_C
    have hco : codegree H b z = 1 := hz.elim codegree_b_of_mem_A codegree_b_of_mem_C
    dsimp only [pb]; rw [lazyStepWeight_def]; dsimp only
    rw [ite_eq_right hzb, eeStepProb_uniform_eq (by omega)]; dsimp only
    rw [ite_eq_left hadj, hco, nonlinearSharpnessHypergraph_degree_b (by omega)]
    have hr1_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : r - 1 ≠ 0)
    have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    dsimp only [n]; push_cast; field_simp [hr1_ne, ht_ne]; ring
  have hpx_b : px b = 1 / (2 * ((D + 1 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
    have hbx : b ≠ x := fun h ↦
      nonlinearSharpness_notMem_A_b r t (by dsimp only [b] at h; exact h ▸ hx)
    have hadj : HAdj H x b := (hAdj_b_of_mem_A hx).symm
    have hco : codegree H x b = 1 := by rw [codegree_comm]; exact codegree_b_of_mem_A hx
    dsimp only [px]; rw [lazyStepWeight_def]; dsimp only
    rw [ite_eq_right hbx, eeStepProb_uniform_eq (by omega)]; dsimp only
    rw [ite_eq_left hadj, hco,
      nonlinearSharpnessHypergraph_degree_of_mem_A_union_C (by omega) (Or.inl hx), Nat.cast_one]
    have hr1_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : r - 1 ≠ 0)
    have hD1_ne : ((D + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : D + 1 ≠ 0)
    dsimp only [D] at hD1_ne ⊢
    field_simp [hr1_ne, hD1_ne]
    ring
  have hpx_C : ∀ {z : NonlinearSharpnessVert r t}, z ∈ nonlinearSharpnessC r t → px z = 0 := by
    intro z hz
    have hzx : z ≠ x := fun h ↦
      Set.disjoint_left.mp (nonlinearSharpness_disjoint_A_C r t) hx (h ▸ hz)
    dsimp only [px]; rw [lazyStepWeight_def, eeStepProb_def]; dsimp only
    rw [ite_eq_right hzx, ite_eq_right (not_hAdj_A_C hx hz), mul_zero]
  have hpb_lt_px_A : ∀ {u : NonlinearSharpnessVert r t}, u ∈ nonlinearSharpnessA r t →
      pb u < px u := by
    intro u hu
    rw [hpb_AC (Or.inl hu)]
    by_cases hux : u = x
    · subst hux
      have hpx_x : px u = 1 / 2 := by dsimp only [px]; rw [lazyStepWeight_def]; simp
      rw [hpx_x, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    · have hadj : HAdj H x u := hAdj_of_mem_A hr ht hx hu (Ne.symm hux)
      have hco_ge : L ≤ codegree H x u := by
        let S : Set (Set (NonlinearSharpnessVert r t)) :=
          {e | e ⊆ nonlinearSharpnessA r t ∧ e.ncard = r ∧ ({x, u} : Set _) ⊆ e}
        have hScard : S.ncard = L := by
          rw [nonlinearSharpness_ncard_subsets_containing (Set.pair_subset hx hu) r
            (by rw [Set.ncard_pair (Ne.symm hux)]; omega),
            nonlinearSharpness_ncard_A, Set.ncard_pair (Ne.symm hux)]
        rw [← hScard, codegree_def]
        refine Set.ncard_le_ncard (fun e ⟨heA, hecard, hxue⟩ ↦ ⟨?_,
          hxue (Set.mem_insert _ _), hxue (Set.mem_insert_of_mem _ rfl)⟩) (Set.toFinite _)
        rw [nonlinearSharpnessHypergraph_edgeSet]
        exact Or.inl (Or.inl (Or.inl ⟨heA, hecard⟩))
      have hden_pos : (0 : ℝ) < 2 * ((D + 1 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ) := by
        have : 0 < r - 1 := by omega
        positivity
      have hpx_u : (L : ℝ) / (2 * ((D + 1 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) ≤ px u := by
        dsimp only [px]; rw [lazyStepWeight_def]; dsimp only
        rw [ite_eq_right hux, eeStepProb_uniform_eq (by omega)]; dsimp only
        rw [ite_eq_left hadj,
          nonlinearSharpnessHypergraph_degree_of_mem_A_union_C (by omega) (Or.inl hx)]
        have heq_rhs : (1 - 1 / 2) *
            ((codegree H x u : ℝ) / (((D + 1 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ))) =
            (codegree H x u : ℝ) / (2 * ((D + 1 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) := by ring
        change (L : ℝ) / (2 * ((D + 1 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) ≤
          (1 - 1 / 2) * ((codegree H x u : ℝ) / (((D + 1 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)))
        rw [heq_rhs]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hco_ge) hden_pos.le
      refine lt_of_lt_of_le ?_ hpx_u
      rw [div_lt_div_iff₀ (by positivity) hden_pos]
      have hid_nat : (n - 1) * L = (r - 1) * D := nonlinearSharpness_dl_identity hr ht
      have hlt_nat : 2 * (D + 1) * (r - 1) < 4 * n * L :=
        calc 2 * (D + 1) * (r - 1)
            ≤ 4 * D * (r - 1) := Nat.mul_le_mul_right (r - 1) (by omega)
          _ = 4 * ((r - 1) * D) := by ring
          _ = 4 * ((n - 1) * L) := by rw [← hid_nat]
          _ < 4 * (n * L) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by omega) hL_pos) (by omega)
          _ = 4 * n * L := by ring
      have hlt_real : ((2 * (D + 1) * (r - 1) : ℕ) : ℝ) < ((4 * n * L : ℕ) : ℝ) :=
        Nat.cast_lt.mpr hlt_nat
      push_cast at hlt_real ⊢; linarith
  have hpx_b_lt_pb_b : px b < pb b := by
    rw [hpx_b, hpb_b]
    have hden_gt : (2 : ℝ) < 2 * ((D + 1 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ) := by
      have hr1 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ r - 1)
      have hD1 : (2 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ D + 1)
      nlinarith
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hsplit_sum : ∀ g : NonlinearSharpnessVert r t → ℝ,
      (∑ z : NonlinearSharpnessVert r t, g z) =
        (∑ p : Fin t × Fin (r - 1), g (Sum.inl p)) +
        (∑ p : Fin t × Fin (r - 1), g (Sum.inr (Sum.inl p))) + g b := fun g ↦ by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), add_assoc]
    rfl
  apply le_antisymm
  · obtain ⟨W, hW, hW_diag⟩ := exists_maxDiag_discreteCoupling hpb hpx
    have hrow_A : ∀ p : Fin t × Fin (r - 1),
        (∑ j : NonlinearSharpnessVert r t, W (Sum.inl p) j * (H.dist (Sum.inl p) j : ℝ)) = 0 := by
      intro p
      let u : NonlinearSharpnessVert r t := Sum.inl p
      have huu : W u u = pb u := by rw [hW_diag u, min_eq_left (hpb_lt_px_A ⟨p, rfl⟩).le]
      have herase0 : ∑ j ∈ Finset.univ.erase u, W u j = 0 := by
        have hs := Finset.add_sum_erase Finset.univ (fun j ↦ W u j) (Finset.mem_univ u)
        linarith [hW.sum_snd u]
      have hj0 : ∀ j ∈ Finset.univ.erase u, W u j = 0 := fun j hj ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hW.nonneg u k)).mp herase0 j hj
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        H.dist_self u, Nat.cast_zero, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun j hj ↦ by rw [hj0 j hj, zero_mul]
    have hcol_b : ∀ u ∈ Finset.univ.erase b, W u b = 0 := by
      have hbb : W b b = px b := by rw [hW_diag b, min_eq_right hpx_b_lt_pb_b.le]
      have herase0 : ∑ u ∈ Finset.univ.erase b, W u b = 0 := by
        have hs := Finset.add_sum_erase Finset.univ (fun u ↦ W u b) (Finset.mem_univ b)
        linarith [hW.sum_fst b]
      exact fun u hu ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hW.nonneg k b)).mp herase0 u hu
    have hcol_C : ∀ (u : NonlinearSharpnessVert r t) (q : Fin t × Fin (r - 1)),
        W u (Sum.inr (Sum.inl q)) = 0 := fun u q ↦
      le_antisymm ((hW.le_right u _).trans_eq (hpx_C ⟨q, rfl⟩)) (hW.nonneg u _)
    have hrow_C : ∀ p : Fin t × Fin (r - 1),
        (∑ j : NonlinearSharpnessVert r t,
          W (Sum.inr (Sum.inl p)) j * (H.dist (Sum.inr (Sum.inl p)) j : ℝ)) =
          2 * (1 / (4 * (n : ℝ))) := by
      intro p
      let u : NonlinearSharpnessVert r t := Sum.inr (Sum.inl p)
      have hub_zero : W u b = 0 := hcol_b u
        (Finset.mem_erase.mpr ⟨by simp [u, b, nonlinearSharpnessB_def], Finset.mem_univ u⟩)
      have hsum_A : (∑ q : Fin t × Fin (r - 1), W u (Sum.inl q)) = pb u := by
        have hs := hW.sum_snd u
        rw [hsplit_sum] at hs
        simp only [hcol_C u, Finset.sum_const_zero, hub_zero, add_zero] at hs
        exact hs
      change (∑ j : NonlinearSharpnessVert r t, W u j * (H.dist u j : ℝ)) = _
      rw [hsplit_sum]
      have hd2 : ∀ q : Fin t × Fin (r - 1), H.dist u (Sum.inl q) = 2 :=
        fun q ↦ dist_C_A_eq_two hr ht ⟨p, rfl⟩ ⟨q, rfl⟩
      simp only [hd2, Nat.cast_ofNat, hcol_C u, zero_mul, Finset.sum_const_zero,
        hub_zero, add_zero, ← Finset.sum_mul, hsum_A]
      dsimp only [u]
      rw [hpb_AC (Or.inr ⟨p, rfl⟩)]
      ring
    have hrow_b :
        (∑ j : NonlinearSharpnessVert r t, W b j * (H.dist b j : ℝ)) = 1 / 2 - px b := by
      have hbb : W b b = px b := by rw [hW_diag b, min_eq_right hpx_b_lt_pb_b.le]
      have hsum_A : (∑ q : Fin t × Fin (r - 1), W b (Sum.inl q)) = 1 / 2 - px b := by
        have hs := hW.sum_snd b
        rw [hsplit_sum] at hs
        simp only [hcol_C b, Finset.sum_const_zero, add_zero, hbb] at hs
        dsimp only [pb] at hpb_b
        linarith
      rw [hsplit_sum]
      have hd1 : ∀ q : Fin t × Fin (r - 1), H.dist b (Sum.inl q) = 1 :=
        fun q ↦ (hAdj_b_of_mem_A ⟨q, rfl⟩).dist_eq_one
      simp only [hd1, Nat.cast_one, mul_one, hcol_C b, zero_mul, Finset.sum_const_zero,
        H.dist_self b, Nat.cast_zero, mul_zero, add_zero, hsum_A]
    have htot : (∑ i : NonlinearSharpnessVert r t, ∑ j : NonlinearSharpnessVert r t,
        W i j * (H.dist i j : ℝ)) =
        1 - 1 / (2 * ((D + 1 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
      rw [hsplit_sum]
      simp only [hrow_A, Finset.sum_const_zero, zero_add, hrow_C, hrow_b, Finset.sum_const,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      have hcard_n : (t : ℝ) * ((r - 1 : ℕ) : ℝ) = (n : ℝ) := by dsimp only [n]; push_cast; rfl
      rw [Nat.cast_mul, hcard_n, hpx_b]
      field_simp [hn_pos.ne']; ring
    exact (wassersteinDist1_half_le_of_isDiscreteCoupling hr ht b x hW).trans_eq htot
  · let g : NonlinearSharpnessVert r t → ℝ := fun z ↦ match z with
      | Sum.inl _ => -1
      | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr _) => 0
    let f : V(H) → ℝ := fun z ↦ g z.1
    have hf_lip : IsOneLipschitz H f := by
      rw [isOneLipschitz_def]; intro u v huv
      rcases u with ⟨p | (p | ⟨⟩), _⟩ <;> rcases v with ⟨q | (q | ⟨⟩), _⟩
      · norm_num [f, g]
      · exact False.elim (not_hAdj_A_C ⟨p, rfl⟩ ⟨q, rfl⟩ huv)
      · norm_num [f, g]
      · exact False.elim (not_hAdj_A_C ⟨q, rfl⟩ ⟨p, rfl⟩ huv.symm)
      · norm_num [f, g]
      · norm_num [f, g]
      · norm_num [f, g]
      · norm_num [f, g]
      · norm_num [f, g]
    have hLF := nonlinearSharpnessHypergraph_isLocallyFinite r t
    have hFL := isFiniteLoopless_of_isUniform
      (nonlinearSharpnessHypergraph_isUniform (r := r) (t := t) (by omega)) (by omega)
    have hP := isNeighborStepKernel_eeStepProb hLF hFL
    have hfin := wassersteinEDist1_lazyWalkMeasure_ne_top hLF hFL hP hP (hAdj_b_of_mem_A hx)
      (α := (1 / 2 : ℝ)) (β := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    rw [← lazyEEMeasure_def, ← lazyEEMeasure_def] at hfin
    have hkr := integral_sub_integral_le_wassersteinDist1 H
      (lazyEEMeasure H (1 / 2) b) (lazyEEMeasure H (1 / 2) x) hfin hf_lip
      (by rw [lazyEEMeasure_eq_finiteProbMeasure]
          exact MeasureTheory.integrable_finiteProbMeasure _ _ _)
      (by rw [lazyEEMeasure_eq_finiteProbMeasure]
          exact MeasureTheory.integrable_finiteProbMeasure _ _ _)
    have hint_b : ∫ z, f (ofHypergraphMetric H z) ∂lazyEEMeasure H (1 / 2) b = 0 := by
      rw [lazyEEMeasure_eq_finiteProbMeasure,
        MeasureTheory.integral_finiteProbMeasure _ hpb.nonneg]
      dsimp only [f, H, vertToMetric]
      simp only [ofHypergraphMetric_toHypergraphMetric, smul_eq_mul]
      change (∑ z, pb z * g z) = 0
      rw [hsplit_sum]
      have hA : ∀ p : Fin t × Fin (r - 1),
          pb (Sum.inl p) * g (Sum.inl p) = -(1 / (4 * (n : ℝ))) := fun p ↦ by
        rw [hpb_AC (Or.inl ⟨p, rfl⟩)]; dsimp only [g]; ring
      have hC : ∀ p : Fin t × Fin (r - 1),
          pb (Sum.inr (Sum.inl p)) * g (Sum.inr (Sum.inl p)) = 1 / (4 * (n : ℝ)) := fun p ↦ by
        rw [hpb_AC (Or.inr ⟨p, rfl⟩)]; dsimp only [g]; ring
      have hb0 : pb b * g b = 0 := by
        rw [show g b = 0 by dsimp only [b, g]; rw [nonlinearSharpnessB_def], mul_zero]
      simp only [hA, hC, hb0, Finset.sum_const, nsmul_eq_mul]; ring
    have hint_x : ∫ z, f (ofHypergraphMetric H z) ∂lazyEEMeasure H (1 / 2) x = px b - 1 := by
      rw [lazyEEMeasure_eq_finiteProbMeasure,
        MeasureTheory.integral_finiteProbMeasure _ hpx.nonneg]
      dsimp only [f, H, vertToMetric]
      simp only [ofHypergraphMetric_toHypergraphMetric, smul_eq_mul]
      change (∑ z, px z * g z) = px b - 1
      rw [hsplit_sum]
      have hA : ∀ p : Fin t × Fin (r - 1),
          px (Sum.inl p) * g (Sum.inl p) = -px (Sum.inl p) := fun p ↦ by
        dsimp only [g]; ring
      have hC : ∀ p : Fin t × Fin (r - 1),
          px (Sum.inr (Sum.inl p)) * g (Sum.inr (Sum.inl p)) = 0 := fun p ↦ by
        rw [hpx_C ⟨p, rfl⟩, zero_mul]
      have hb0 : px b * g b = 0 := by
        rw [show g b = 0 by dsimp only [b, g]; rw [nonlinearSharpnessB_def], mul_zero]
      have hsum1 := hpx.sum_eq_one
      rw [hsplit_sum] at hsum1
      have hsumC0 : (∑ p : Fin t × Fin (r - 1), px (Sum.inr (Sum.inl p))) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ hpx_C ⟨p, rfl⟩
      rw [hsumC0, add_zero] at hsum1
      simp only [hA, hC, hb0, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib]
      linarith
    rw [hint_b, hint_x, hpx_b] at hkr; linarith

private lemma wassersteinDist1_half_lt_one_of_hAdj {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t)
    {x y : NonlinearSharpnessVert r t}
    (hxy : HAdj (nonlinearSharpnessHypergraph r t) x y) :
    wassersteinDist1 (nonlinearSharpnessHypergraph r t)
      (lazyEEMeasure (nonlinearSharpnessHypergraph r t) (1 / 2) x)
      (lazyEEMeasure (nonlinearSharpnessHypergraph r t) (1 / 2) y) < 1 := by
  let H := nonlinearSharpnessHypergraph r t
  have hbA : ∀ {u : NonlinearSharpnessVert r t}, u ∈ nonlinearSharpnessA r t →
      wassersteinDist1 H (lazyEEMeasure H (1 / 2) (nonlinearSharpnessB r t))
        (lazyEEMeasure H (1 / 2) u) < 1 := fun {u} hu ↦ by
    rw [nonlinearSharpnessHypergraph_wassersteinDist1_half_b_of_mem_A hr ht hu]
    have : 0 < r - 1 := by omega
    have hpos : (0 : ℝ) <
        1 / (2 * (((t * (r - 1) - 1).choose (r - 1) + 1 : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
      positivity
    linarith
  rcases nonlinearSharpness_vert_trichotomy x with hxA | ⟨p, rfl⟩ | rfl <;>
    rcases nonlinearSharpness_vert_trichotomy y with hyA | ⟨q, rfl⟩ | rfl
  · exact nonlinearSharpnessHypergraph_wassersteinDist1_half_lt_one_of_mem_A hr ht hxA hyA hxy.ne
  · exact False.elim (not_hAdj_A_C hxA ⟨q, rfl⟩ hxy)
  · rw [wassersteinDist1_comm_nonlinear]; exact hbA hxA
  · exact False.elim (not_hAdj_A_C hyA ⟨p, rfl⟩ hxy.symm)
  · rw [← wassersteinDist1_lazyEE_swapAC (by omega)]
    exact nonlinearSharpnessHypergraph_wassersteinDist1_half_lt_one_of_mem_A hr ht
      ⟨p, rfl⟩ ⟨q, rfl⟩ ((nonlinearSharpnessSwapAC r t).injective.ne hxy.ne)
  · rw [← wassersteinDist1_lazyEE_swapAC (by omega), nonlinearSharpnessSwapAC_b,
      wassersteinDist1_comm_nonlinear]
    exact hbA ⟨p, rfl⟩
  · exact hbA hyA
  · rw [← wassersteinDist1_lazyEE_swapAC (by omega), nonlinearSharpnessSwapAC_b]
    exact hbA ⟨q, rfl⟩
  · exact False.elim (hxy.ne rfl)

/-- For `3 ≤ r` and `2 ≤ t`, `\mathcal{H}_{r,t}` has strictly positive Lin--Lu--Yau curvature. -/
theorem nonlinearSharpnessHypergraph_hasPosLLYCurvature {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) :
    HasPosLLYCurvature (nonlinearSharpnessHypergraph r t) := by
  rw [hasPosLLYCurvature_def]; intro x y hxy
  have hLF := nonlinearSharpnessHypergraph_isLocallyFinite r t
  have hFL := isFiniteLoopless_of_isUniform
    (nonlinearSharpnessHypergraph_isUniform (r := r) (t := t) (by omega)) (by omega)
  rw [linLuYauCurvature_eq_two_mul_half hLF hFL hxy, ollivierRicci_of_hAdj (1 / 2) hxy]
  linarith [wassersteinDist1_half_lt_one_of_hAdj hr ht hxy]

/-- For `3 ≤ r` and `2 ≤ t`, `\mathcal{H}_{r,t}` also has strictly positive weighted-edges (WE)
Lin--Lu--Yau curvature across every strictly adjacent pair `HAdj (\mathcal{H}_{r,t}) x y`. -/
theorem nonlinearSharpnessHypergraph_pos_we_linLuYau {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t)
    {x y : NonlinearSharpnessVert r t}
    (hxy : HAdj (nonlinearSharpnessHypergraph r t) x y) :
    0 < walkLinLuYau (nonlinearSharpnessHypergraph r t)
      (weStepProb (nonlinearSharpnessHypergraph r t)) x y := by
  rw [walkLinLuYau_we_eq_ee_of_isUniform
    (nonlinearSharpnessHypergraph_isLocallyFinite r t)
    (nonlinearSharpnessHypergraph_isUniform (r := r) (by omega)) x y]
  exact nonlinearSharpnessHypergraph_hasPosLLYCurvature hr ht x y hxy

/-- Uniform nonlinear sharpness theorem: for every `r ≥ 3` and `t ≥ 2`, there exists a finite,
connected, simple (Sperner), nonlinear, `r`-uniform hypergraph with strictly positive Lin--Lu--Yau
curvature whose edge-connectivity equals `\delta(H) - t`. -/
theorem exists_uniform_nonlinear_sharpness {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) :
    ∃ (V : Type) (H : Hypergraph V),
      V(H).Finite ∧ H.IsConnected ∧ H.IsSperner ∧ ¬ H.IsLinear ∧ H.IsUniform r ∧
      HasPosLLYCurvature H ∧
      t ≤ H.minDegree ∧ edgeConnectivity H = H.minDegree - t ∧
      (edgeConnectivity H : ℤ) = (H.minDegree : ℤ) - (t : ℤ) := by
  refine ⟨NonlinearSharpnessVert r t, nonlinearSharpnessHypergraph r t,
    nonlinearSharpnessHypergraph_finite_vertexSet r t,
    nonlinearSharpnessHypergraph_isConnected hr ht,
    nonlinearSharpnessHypergraph_isSperner (by omega),
    nonlinearSharpnessHypergraph_not_isLinear hr ht,
    nonlinearSharpnessHypergraph_isUniform (by omega),
    nonlinearSharpnessHypergraph_hasPosLLYCurvature hr ht, ?_,
    nonlinearSharpnessHypergraph_edgeConnectivity_eq_minDegree_sub hr ht, ?_⟩
  · rw [nonlinearSharpnessHypergraph_minDegree hr ht]; omega
  · rw [nonlinearSharpnessHypergraph_edgeConnectivity hr ht,
      nonlinearSharpnessHypergraph_minDegree hr ht]
    push_cast; omega

end Curvature

end Papers.arxiv_2608_06029
