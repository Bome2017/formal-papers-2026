module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Maximum Spanning
   Trees of Random Geometric Graphs With Independent Edge Weights", arXiv:2608.08529 (v1),
   https://arxiv.org/abs/2608.08529v1. Original paper copyright (c) 2026 Ghurumuruhan Ganesan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08529/README.md.
-/

public import Papers.arxiv_2608_08529.DegreeConcentration
public import Papers.arxiv_2608_08529.GreedyPathMoment

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lower Deviation and Expectation Bounds for Maximum Spanning Trees of BRGGs

This module formalizes **Theorem 1(a)** (`\label{thm_mst_max}`, eq. `\eqref{low_dev}`) from
Ghurumuruhan Ganesan, *Maximum Spanning Trees of Random Geometric Graphs With Independent Edge
Weights* (`arXiv:2608.08529v1`), integrating the cell-level greedy heavy-edge lower-tail bound
(`GreedyPathMoment`) over the full BRGG product measure, stitching cell spanning trees via
`sum_maxSpanningTreeWeight_induce_le_of_chain`, and establishing high-probability lower deviation
and expectation lower bounds for `maxTreeWeight`.

## Main declarations

* `Papers.arxiv_2608_08529.thm_mst_max_lower_deviation`,
  `Papers.arxiv_2608_08529.thm_mst_max_lower_lintegral`,
  `Papers.arxiv_2608_08529.thm_mst_max_lower_expectation`,
  `Papers.arxiv_2608_08529.thm_mst_max_lower`: Theorem 1(a) lower deviation, `lintegral`,
  and expectation lower bounds (`\label{thm_mst_max}`, `\eqref{low_dev}`).

## Source correspondence

* Section 2 proof of Theorem 1(a) (`\label{thm_mst_max}`, eqs. `\eqref{neha_tits}`–
  `\eqref{tau_nn_ax}`, `\eqref{low_dev}`): product integration, cell stitching,
  and Theorem 1(a) bounds.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

/-! ### 1. Product-Measure Integration and Cell Stitching -/

section ProductIntegration

private lemma hasBoundedSquareDensity_ε₁_le_one {μX : Measure Point2} {ε₁ ε₂ : ℝ}
    (hX : HasBoundedSquareDensity μX ε₁ ε₂) : ε₁ ≤ 1 := by
  have h1 := (hX.measureReal_subset_bounds measurableSet_unitSquare Subset.rfl).1
  have hvol : volume.real unitSquare = 1 := by
    rw [measureReal_def, volume_unitSquare, ENNReal.toReal_one]
  rw [hvol, mul_one, hX.measureReal_unitSquare] at h1
  exact h1

/-- Vertices of `Fin n` assigned to grid sub-square `idx`. -/
private noncomputable def cellVertices {n : ℕ} (k : ℕ) (hk : 0 < k)
    (idx : Fin (k * k)) (X : Fin n → Point2) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v : Fin n ↦ cellOf k hk (X v) = idx

private lemma card_cellVertices_eq_cellCount {n : ℕ} (k : ℕ) (hk : 0 < k)
    (idx : Fin (k * k)) (X : Fin n → Point2) :
    (cellVertices k hk idx X).card = cellCount ∅ k hk idx X := by
  classical
  rw [cellVertices, cellCount_def]
  congr 1
  ext v
  simp

private lemma gridSideCount_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < gridSideCount r := by
  have := four_le_gridSideCount hr0 hr1
  omega

/-- Cell-level count of heavy edges (`≥ z_n`) along the canonical greedy walk in cell `idx`. -/
private noncomputable def cellGreedyGoodCount (n : ℕ) (r ε₁ p : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (μW : Measure ℝ) (idx : Fin (gridSideCount r * gridSideCount r))
    (ω : BRGGSample n) : ℕ := by
  classical
  let k := gridSideCount r
  have hk : 0 < k := gridSideCount_pos hr0 hr1
  let U := cellVertices k hk idx ω.1
  let m := Nat.floor (3 * ε₁ * (n : ℝ) * r ^ 2 / 400)
  let z_n := weightQuantile μW (ε₁ * (n : ℝ) * r ^ 2 * p / 3200) / 2
  exact if hU : 1 + m ≤ U.card then
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    greedyGoodCount U ω.2.1 ω.2.2 z_n m {hne.choose} hne.choose
  else 0

private lemma cellGreedyGoodCount_eq_of_le (n : ℕ) (r ε₁ p : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (μW : Measure ℝ) (idx : Fin (gridSideCount r * gridSideCount r))
    (X : Fin n → Point2) (Z : EdgeIdx n → Bool) (W : EdgeIdx n → ℝ)
    (hU : 1 + Nat.floor (3 * ε₁ * (n : ℝ) * r ^ 2 / 400) ≤
      (cellVertices (gridSideCount r) (gridSideCount_pos hr0 hr1) idx X).card) :
    let U := cellVertices (gridSideCount r) (gridSideCount_pos hr0 hr1) idx X
    let m := Nat.floor (3 * ε₁ * (n : ℝ) * r ^ 2 / 400)
    let z_n := weightQuantile μW (ε₁ * (n : ℝ) * r ^ 2 * p / 3200) / 2
    have hne : U.Nonempty :=
      Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.add_pos_left Nat.one_pos _) hU)
    cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx (X, Z, W) =
      greedyGoodCount U Z W z_n m {hne.choose} hne.choose := by
  dsimp [cellGreedyGoodCount]
  exact dite_eq_left hU

private lemma measurable_cellVertices (n : ℕ) (k : ℕ) (hk : 0 < k) (idx : Fin (k * k)) :
    @Measurable (Fin n → Point2) (Finset (Fin n)) _ ⊤ (cellVertices k hk idx) := by
  classical
  let _ : MeasurableSpace (Finset (Fin n)) := ⊤
  intro S _
  have hS : S = ⋃ U ∈ S, ({U} : Set (Finset (Fin n))) := (Set.biUnion_of_singleton S).symm
  rw [hS, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.toFinite S).countable fun U _ ↦ ?_
  have hpre : cellVertices k hk idx ⁻¹' {U} =
      ⋂ v : Fin n,
        if v ∈ U then
          (fun X : Fin n → Point2 ↦ cellOf k hk (X v)) ⁻¹' {idx}
        else
          ((fun X : Fin n → Point2 ↦ cellOf k hk (X v)) ⁻¹' {idx})ᶜ := by
    ext X
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, cellVertices,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter]
    refine forall_congr' fun v ↦ ?_
    by_cases hv : v ∈ U <;> simp [hv]
  rw [hpre]
  refine MeasurableSet.iInter fun v ↦ ?_
  have hm : MeasurableSet ((fun X : Fin n → Point2 ↦ cellOf k hk (X v)) ⁻¹' {idx}) :=
    ((measurable_cellOf hk).comp
      (measurable_pi_apply v : Measurable fun X : Fin n → Point2 ↦ X v))
      (measurableSet_singleton idx)
  by_cases hv : v ∈ U
  · simpa [hv] using hm
  · simpa [hv] using hm.compl

private lemma measurable_cellGreedyGoodCount (n : ℕ) (r ε₁ p : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (μW : Measure ℝ) (idx : Fin (gridSideCount r * gridSideCount r)) :
    Measurable (cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx) := by
  classical
  let k := gridSideCount r
  have hk : 0 < k := gridSideCount_pos hr0 hr1
  let m := Nat.floor (3 * ε₁ * (n : ℝ) * r ^ 2 / 400)
  let z_n := weightQuantile μW (ε₁ * (n : ℝ) * r ^ 2 * p / 3200) / 2
  have heq : cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx =
      fun ω : BRGGSample n ↦
        ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset,
          if cellVertices k hk idx ω.1 = U then
            if hU : 1 + m ≤ U.card then
              have hne : U.Nonempty := Finset.card_pos.mp (by omega)
              greedyGoodCount U ω.2.1 ω.2.2 z_n m {hne.choose} hne.choose
            else 0
          else 0 := by
    ext ω
    rw [Finset.sum_eq_single_of_mem (cellVertices k hk idx ω.1)
      (Finset.mem_powerset.mpr (Finset.subset_univ _))]
    · dsimp [cellGreedyGoodCount]
      simp only [ite_true, k, m, z_n]
    · intro U _ hne
      rw [ite_eq_right hne.symm]
  rw [heq]
  refine Finset.measurable_sum _ fun U _ ↦ ?_
  have hU_meas : MeasurableSet {ω : BRGGSample n | cellVertices k hk idx ω.1 = U} :=
    measurable_fst (@measurable_cellVertices n k hk idx {U} trivial)
  by_cases hU : 1 + m ≤ U.card
  · simp only [dite_eq_left hU]
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    let e := (MeasurableEquiv.arrowProdEquivProdArrow Bool ℝ (EdgeIdx n)).symm
    have hcomp : (fun ω : BRGGSample n ↦
        greedyGoodCount U ω.2.1 ω.2.2 z_n m {hne.choose} hne.choose) =
        (fun zw : EdgeSample n ↦
          greedyGoodCount U (fun i ↦ (zw i).1) (fun i ↦ (zw i).2) z_n m {hne.choose} hne.choose) ∘
          (e ∘ Prod.snd) := by
      ext ω; rfl
    have hcard : ({hne.choose} : Finset (Fin n)).card + m ≤ U.card := by simpa using hU
    have hbody : Measurable fun ω : BRGGSample n ↦
        greedyGoodCount U ω.2.1 ω.2.2 z_n m {hne.choose} hne.choose := by
      rw [hcomp]
      exact (measurable_greedyGoodCount U z_n m
        (Finset.singleton_subset_iff.mpr hne.choose_spec)
        (Finset.mem_singleton_self _) hcard).comp (e.measurable.comp measurable_snd)
    exact Measurable.ite hU_meas hbody measurable_const
  · simp only [dite_eq_right hU, ite_self]
    exact measurable_const

/-- Bad event on `eventVert`: at least one cell `idx` fails to achieve `> (1 / 12) * L₀`
heavy edges along its greedy walk. -/
private noncomputable def badPathEvent (n : ℕ) (r ε₁ p : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (μW : Measure ℝ) : Set (BRGGSample n) :=
  let k := gridSideCount r
  let m := Nat.floor (3 * ε₁ * (n : ℝ) * r ^ 2 / 400)
  {ω : BRGGSample n |
    ∃ idx : Fin (k * k),
      (cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx ω : ℝ) ≤ (1 / 12 : ℝ) * (m : ℝ)}

private lemma measurableSet_badPathEvent (n : ℕ) (r ε₁ p : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (μW : Measure ℝ) : MeasurableSet (badPathEvent n r ε₁ p hr0 hr1 μW) := by
  dsimp [badPathEvent]
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun idx ↦ ?_
  have hm : Measurable fun ω : BRGGSample n ↦
      (cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx ω : ℝ) :=
    measurable_from_top.comp (measurable_cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx)
  exact measurableSet_le hm measurable_const

/-- Union bound over all `k²` grid cells integrated over `eventVert` (`\eqref{jyothi_tits_two}`):
`(brggMeasure n p μX μW).real (eventVert ... ∩ badPathEvent ...) ≤`
`Real.exp (-(ε₁ / 800) * n * r² * p)`. -/
private lemma measureReal_eventVert_inter_badPath_le
    {n : ℕ} (hn : 25 ≤ n)
    {μX : Measure Point2} {ε₁ ε₂ : ℝ} (hX : HasBoundedSquareDensity μX ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hbig : 3200 < ε₁ * (n : ℝ) * r ^ 2 * p)
    (hlog : 2 * Real.log (n : ℝ) ≤ (ε₁ / 800) * (n : ℝ) * r ^ 2 * p) :
    (brggMeasure n p μX μW).real
      (eventVert r hr0 hr1 ε₁ ε₂ ∅ ∩ badPathEvent n r ε₁ p hr0 hr1 μW) ≤
      Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p) := by
  classical
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  have hε₁ : 0 < ε₁ := hX.ε₁_pos
  have hε₁_1 : ε₁ ≤ 1 := hasBoundedSquareDensity_ε₁_le_one hX
  let k := gridSideCount r
  have hk : 0 < k := gridSideCount_pos hr0 hr1
  let m := Nat.floor (3 * ε₁ * (n : ℝ) * r ^ 2 / 400)
  have hnr2p_ge : 3200 / ε₁ < (n : ℝ) * r ^ 2 * p := (div_lt_iff₀ hε₁).mpr (by linarith)
  have hnr2_ge : (n : ℝ) * r ^ 2 * p ≤ (n : ℝ) * r ^ 2 := by
    nlinarith [show 0 ≤ (n : ℝ) * r ^ 2 by positivity]
  have heps_nr2 : 3200 < ε₁ * (n : ℝ) * r ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hnr2_ge hε₁.le
    linarith [show ε₁ * ((n : ℝ) * r ^ 2 * p) = ε₁ * (n : ℝ) * r ^ 2 * p by ring,
      show ε₁ * ((n : ℝ) * r ^ 2) = ε₁ * (n : ℝ) * r ^ 2 by ring]
  have hm_lb : ε₁ * (n : ℝ) * r ^ 2 / 200 ≤ (m : ℝ) := by
    have hfl : 3 * ε₁ * (n : ℝ) * r ^ 2 / 400 - 1 < (m : ℝ) :=
      Nat.sub_one_lt_floor (3 * ε₁ * (n : ℝ) * r ^ 2 / 400)
    linarith
  have hm_le : (m : ℝ) ≤ 3 * ε₁ * (n : ℝ) * r ^ 2 / 400 :=
    Nat.floor_le (by positivity)
  let E_vert_x : Set (Fin n → Point2) :=
    {X | (∀ v : Fin n, X v ∈ unitSquare) ∧
      ∀ idx : Fin (k * k),
        ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount ∅ k hk idx X : ℝ) ∧
          (cellCount ∅ k hk idx X : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2}
  let E_bad : Set (BRGGSample n) :=
    eventVert r hr0 hr1 ε₁ ε₂ ∅ ∩ badPathEvent n r ε₁ p hr0 hr1 μW
  have hE_bad_meas : MeasurableSet E_bad :=
    (measurableSet_eventVert r hr0 hr1 ε₁ ε₂ ∅).inter
      (measurableSet_badPathEvent n r ε₁ p hr0 hr1 μW)
  let μX_pi : Measure (Fin n → Point2) := Measure.pi fun _ : Fin n ↦ μX
  let μZW : Measure ((EdgeIdx n → Bool) × (EdgeIdx n → ℝ)) :=
    (Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p).prod
      (Measure.pi fun _ : EdgeIdx n ↦ μW)
  have : IsProbabilityMeasure μZW := by dsimp [μZW]; infer_instance
  let φ : EdgeSample n ≃ᵐ (EdgeIdx n → Bool) × (EdgeIdx n → ℝ) :=
    MeasurableEquiv.arrowProdEquivProdArrow Bool ℝ (EdgeIdx n)
  have mp_φ : MeasurePreserving φ (edgeProdMeasure n p μW) μZW :=
    measurePreserving_arrowProdEquivProdArrow Bool ℝ (EdgeIdx n)
      (fun _ ↦ bernoulliBoolMeasure p) (fun _ ↦ μW)
  have hslice_le : ∀ X : Fin n → Point2,
      μZW (Prod.mk X ⁻¹' E_bad) ≤ ENNReal.ofReal (((k * k : ℕ) : ℝ) * Real.exp (-(m : ℝ) / 2)) := by
    intro X
    by_cases hXmem : X ∈ E_vert_x
    · rw [← ofReal_measureReal (measure_ne_top μZW _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub_zw : Prod.mk X ⁻¹' E_bad ⊆
          ⋃ idx : Fin (k * k),
            {zw : (EdgeIdx n → Bool) × (EdgeIdx n → ℝ) |
              (cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx (X, zw) : ℝ) ≤
                (1 / 12 : ℝ) * (m : ℝ)} := by
        intro zw hzw
        exact Set.mem_iUnion.mpr hzw.2
      have hidx_bound : ∀ idx : Fin (k * k),
          μZW.real {zw : (EdgeIdx n → Bool) × (EdgeIdx n → ℝ) |
            (cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx (X, zw) : ℝ) ≤
              (1 / 12 : ℝ) * (m : ℝ)} ≤
            Real.exp (-(m : ℝ) / 2) := by
        intro idx
        let U := cellVertices k hk idx X
        have hU_lb : ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (U.card : ℝ) := by
          rw [card_cellVertices_eq_cellCount]
          exact (hXmem.2 idx).1
        have h1m : 1 + m ≤ U.card := by
          have hreal : ((1 + m : ℕ) : ℝ) ≤ (U.card : ℝ) := by
            push_cast
            linarith
          exact_mod_cast hreal
        have hne : U.Nonempty := Finset.card_pos.mp (by omega)
        let z_n := weightQuantile μW (ε₁ * (n : ℝ) * r ^ 2 * p / 3200) / 2
        have hpre_φ : φ ⁻¹' {zw : (EdgeIdx n → Bool) × (EdgeIdx n → ℝ) |
            (cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx (X, zw) : ℝ) ≤
              (1 / 12 : ℝ) * (m : ℝ)} =
            {zw : EdgeSample n |
              (greedyGoodCount U (fun e ↦ (zw e).1) (fun e ↦ (zw e).2) z_n m
                {hne.choose} hne.choose : ℝ) ≤ (1 / 12 : ℝ) * (m : ℝ)} := by
          ext zw
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          rw [show (φ zw : (EdgeIdx n → Bool) × (EdgeIdx n → ℝ)) =
            (fun e ↦ (zw e).1, fun e ↦ (zw e).2) from rfl,
            cellGreedyGoodCount_eq_of_le n r ε₁ p hr0 hr1 μW idx X _ _ h1m]
        have hmeas_target : MeasurableSet
            {zw : (EdgeIdx n → Bool) × (EdgeIdx n → ℝ) |
              (cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx (X, zw) : ℝ) ≤
                (1 / 12 : ℝ) * (m : ℝ)} := by
          change MeasurableSet (Prod.mk X ⁻¹'
            {ω : BRGGSample n | (cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx ω : ℝ) ≤
              (1 / 12 : ℝ) * (m : ℝ)})
          exact measurable_prodMk_left (measurableSet_le
            (measurable_from_top.comp (measurable_cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx))
            measurable_const)
        rw [measureReal_def, ← mp_φ.measure_preimage hmeas_target.nullMeasurableSet,
          ← measureReal_def, hpre_φ]
        exact measureReal_greedyGoodCount_le_twelfth_le (n := n) hpos hp0 hp1 hU_lb hbig
          hne.choose_spec
      calc
        μZW.real (Prod.mk X ⁻¹' E_bad)
          ≤ μZW.real (⋃ idx : Fin (k * k),
              {zw : (EdgeIdx n → Bool) × (EdgeIdx n → ℝ) |
                (cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx (X, zw) : ℝ) ≤
                  (1 / 12 : ℝ) * (m : ℝ)}) :=
            measureReal_mono hsub_zw (measure_ne_top _ _)
        _ ≤ ∑ idx : Fin (k * k),
              μZW.real {zw : (EdgeIdx n → Bool) × (EdgeIdx n → ℝ) |
                (cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx (X, zw) : ℝ) ≤
                  (1 / 12 : ℝ) * (m : ℝ)} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ((k * k : ℕ) : ℝ) * Real.exp (-(m : ℝ) / 2) :=
            (Finset.sum_le_sum fun idx _ ↦ hidx_bound idx).trans (by simp)
    · have hemp : Prod.mk X ⁻¹' E_bad = ∅ := by
        ext zw
        exact ⟨fun hzw ↦ False.elim (hXmem ((mem_eventVert r hr0 hr1 ε₁ ε₂ ∅ (X, zw)).mp hzw.1)),
          fun hzw ↦ False.elim hzw⟩
      rw [hemp, measure_empty]
      exact bot_le
  have hk2_le_25n : ((k * k : ℕ) : ℝ) ≤ 25 * (n : ℝ) := by
    have hinv := inv_gridSideCount_bounds hr0 hr1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk_le : (k : ℝ) ≤ 5 / r := by
      have h1 : r * (k : ℝ) < 5 := by
        have h := (div_lt_div_iff₀ (by norm_num) hk_pos).mp hinv.1
        linarith
      exact (le_div_iff₀ hr0).mpr (by linarith)
    have hkr : (k : ℝ) * r ≤ 5 := (le_div_iff₀ hr0).mp hk_le
    have hkr_nn : 0 ≤ (k : ℝ) * r := by positivity
    have hkr2 : ((k : ℝ) * r) ^ 2 ≤ 25 := (sq_le_sq' (by linarith) hkr).trans (by norm_num)
    have hnr2_1 : 1 ≤ (n : ℝ) * r ^ 2 := by
      have hnr2_nn : 0 ≤ (n : ℝ) * r ^ 2 := by positivity
      have h1 : ε₁ * ((n : ℝ) * r ^ 2) ≤ 1 * ((n : ℝ) * r ^ 2) :=
        mul_le_mul_of_nonneg_right hε₁_1 hnr2_nn
      linarith [show ε₁ * ((n : ℝ) * r ^ 2) = ε₁ * (n : ℝ) * r ^ 2 by ring]
    push_cast
    have h1 : (k : ℝ) * (k : ℝ) * r ^ 2 ≤ 25 := by
      linarith [show (k : ℝ) * (k : ℝ) * r ^ 2 = ((k : ℝ) * r) ^ 2 by ring]
    have h2 : ((k : ℝ) * (k : ℝ) * r ^ 2) * (n : ℝ) ≤ 25 * (n : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)
    have h3 : (k : ℝ) * (k : ℝ) * 1 ≤ (k : ℝ) * (k : ℝ) * ((n : ℝ) * r ^ 2) :=
      mul_le_mul_of_nonneg_left hnr2_1 (by positivity)
    linarith [show (k : ℝ) * (k : ℝ) * ((n : ℝ) * r ^ 2) =
      ((k : ℝ) * (k : ℝ) * r ^ 2) * (n : ℝ) by ring]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h25n_exp : 25 * (n : ℝ) * Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p) ≤ 1 := by
    have hexp_le : Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p) ≤ ((n : ℝ) * (n : ℝ))⁻¹ := by
      have harg : -(ε₁ / 800) * (n : ℝ) * r ^ 2 * p ≤ -(Real.log (n : ℝ) + Real.log (n : ℝ)) := by
        linarith
      calc
        Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p)
          ≤ Real.exp (-(Real.log (n : ℝ) + Real.log (n : ℝ))) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log (n : ℝ)) * Real.exp (Real.log (n : ℝ)))⁻¹ := by
            rw [Real.exp_neg, Real.exp_add]
        _ = ((n : ℝ) * (n : ℝ))⁻¹ := by rw [Real.exp_log hn_pos]
    have hn25 : (25 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc
      25 * (n : ℝ) * Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p)
        ≤ 25 * (n : ℝ) * ((n : ℝ) * (n : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 25 / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ 1 := (div_le_one hn_pos).mpr hn25
  have hm_half_ge : 2 * ((ε₁ / 800) * (n : ℝ) * r ^ 2 * p) ≤ (m : ℝ) / 2 := by
    have h1 : (ε₁ / 400) * (n : ℝ) * r ^ 2 * p ≤ (ε₁ / 400) * (n : ℝ) * r ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hnr2_ge (by positivity : 0 ≤ ε₁ / 400)
      linarith [show (ε₁ / 400) * ((n : ℝ) * r ^ 2 * p) =
        (ε₁ / 400) * (n : ℝ) * r ^ 2 * p by ring,
        show (ε₁ / 400) * ((n : ℝ) * r ^ 2) =
        (ε₁ / 400) * (n : ℝ) * r ^ 2 by ring]
    linarith
  have hfinal_alg : ((k * k : ℕ) : ℝ) * Real.exp (-(m : ℝ) / 2) ≤
      Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p) := by
    have hexp_m : Real.exp (-(m : ℝ) / 2) ≤
        Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p) *
          Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith
    calc
      ((k * k : ℕ) : ℝ) * Real.exp (-(m : ℝ) / 2)
        ≤ (25 * (n : ℝ)) *
            (Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p) *
              Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p)) :=
          mul_le_mul hk2_le_25n hexp_m (Real.exp_nonneg _) (by positivity)
      _ = (25 * (n : ℝ) * Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p)) *
            Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p) := by ring
      _ ≤ 1 * Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p) :=
          mul_le_mul_of_nonneg_right h25n_exp (Real.exp_nonneg _)
      _ = Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p) := one_mul _
  have hprod_eq : (brggMeasure n p μX μW).real E_bad =
      (∫⁻ X, μZW (Prod.mk X ⁻¹' E_bad) ∂μX_pi).toReal := by
    rw [measureReal_def, brggMeasure_def, Measure.prod_apply hE_bad_meas]
  have hlint : ∫⁻ X, μZW (Prod.mk X ⁻¹' E_bad) ∂μX_pi ≤
      ENNReal.ofReal (((k * k : ℕ) : ℝ) * Real.exp (-(m : ℝ) / 2)) := by
    refine (lintegral_mono hslice_le).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  rw [hprod_eq]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hlint).trans hfinal_alg

/-- Deterministic lower bound (`\eqref{neha_tits}`–`\eqref{tau_nn_ax}`): on
`eventTot r hr0 hr1 ε₁ ε₂ ∅ ∩ (badPathEvent n r ε₁ p hr0 hr1 μW)ᶜ ∩ {ω | ∀ e, 0 ≤ ω.2.2 e}`,
for any `0 < γ ≤ min (ε₁ / 300) (ε₁ / 3200)` with `0 < γ * n * r² * p`,
`γ * n * weightQuantile μW (γ * n * r² * p) ≤ maxTreeWeight r ω`. -/
private lemma lower_bound_of_good_sample
    {n : ℕ} {μW : Measure ℝ} [IsProbabilityMeasure μW]
    {r p ε₁ ε₂ γ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp0 : 0 < p) (hp1 : p ≤ 1) (hε₁ : 0 < ε₁)
    (hγ0 : 0 < γ) (hγ_300 : γ ≤ ε₁ / 300) (hγ_3200 : γ ≤ ε₁ / 3200)
    (hbig : 3200 < ε₁ * (n : ℝ) * r ^ 2 * p)
    {ω : BRGGSample n}
    (htot : ω ∈ eventTot r hr0 hr1 ε₁ ε₂ ∅)
    (hnot_bad : ω ∉ badPathEvent n r ε₁ p hr0 hr1 μW)
    (hW : ∀ e, 0 ≤ ω.2.2 e) :
    γ * (n : ℝ) * weightQuantile μW (γ * (n : ℝ) * r ^ 2 * p) ≤ maxTreeWeight r ω := by
  let k := gridSideCount r
  have hk : 0 < k := gridSideCount_pos hr0 hr1
  let m := Nat.floor (3 * ε₁ * (n : ℝ) * r ^ 2 / 400)
  let z_n := weightQuantile μW (ε₁ * (n : ℝ) * r ^ 2 * p / 3200) / 2
  rw [mem_eventTot, mem_eventVert, mem_eventCon, mem_eventCross] at htot
  obtain ⟨⟨⟨hXunit, hXcnt⟩, hcon⟩, hcross⟩ := htot
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra h0
    have hn0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg n)
    rw [hn0] at hbig
    ring_nf at hbig
    linarith
  have hnr2_ge : (n : ℝ) * r ^ 2 * p ≤ (n : ℝ) * r ^ 2 := by
    nlinarith [show 0 ≤ (n : ℝ) * r ^ 2 by positivity]
  have heps_nr2 : 3200 < ε₁ * (n : ℝ) * r ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hnr2_ge hε₁.le
    linarith [show ε₁ * ((n : ℝ) * r ^ 2 * p) = ε₁ * (n : ℝ) * r ^ 2 * p by ring,
      show ε₁ * ((n : ℝ) * r ^ 2) = ε₁ * (n : ℝ) * r ^ 2 by ring]
  have hm_lb : ε₁ * (n : ℝ) * r ^ 2 / 200 ≤ (m : ℝ) := by
    have hfl : 3 * ε₁ * (n : ℝ) * r ^ 2 / 400 - 1 < (m : ℝ) :=
      Nat.sub_one_lt_floor (3 * ε₁ * (n : ℝ) * r ^ 2 / 400)
    linarith
  have hm_le : (m : ℝ) ≤ 3 * ε₁ * (n : ℝ) * r ^ 2 / 400 :=
    Nat.floor_le (by positivity)
  have hcell_bound : ∀ idx : Fin (k * k),
      z_n * (ε₁ * (n : ℝ) * r ^ 2 / 2400) ≤
        maxSpanningTreeWeight (cellSubgraph r ω.1 ω.2.1 ∅ k hk idx)
          (fun e ↦ edgeWeight ω.2.2 (e.map Subtype.val)) := by
    intro idx
    let U := cellVertices k hk idx ω.1
    have hU_lb : ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (U.card : ℝ) := by
      rw [card_cellVertices_eq_cellCount]
      exact (hXcnt idx).1
    have h1m : 1 + m ≤ U.card := by
      have hreal : ((1 + m : ℕ) : ℝ) ≤ (U.card : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hreal
    have hne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hgood_gt : (1 / 12 : ℝ) * (m : ℝ) <
        (cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx ω : ℝ) := by
      by_contra hle
      push Not at hle
      exact hnot_bad ⟨idx, hle⟩
    have hgood_eq : cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx ω =
        greedyGoodCount U ω.2.1 ω.2.2 z_n m {hne.choose} hne.choose :=
      cellGreedyGoodCount_eq_of_le n r ε₁ p hr0 hr1 μW idx ω.1 ω.2.1 ω.2.2 h1m
    have hU_mem : ∀ x ∈ U, cellOf k hk (ω.1 x) = idx := fun x hx ↦
      (Finset.mem_filter.mp hx).2
    have hzn_nn : 0 ≤ z_n := div_nonneg (weightQuantile_nonneg _ _) (by norm_num)
    have hwalk := mul_greedyGoodCount_le_maxSpanningTreeWeight_cellSubgraph hr0 hr1 hW idx
      (hcon idx) hXunit hU_mem hne.choose_spec h1m hzn_nn
    rw [← hgood_eq] at hwalk
    have hcnt_lb : ε₁ * (n : ℝ) * r ^ 2 / 2400 ≤
        (cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx ω : ℝ) := by
      linarith
    calc
      z_n * (ε₁ * (n : ℝ) * r ^ 2 / 2400)
        ≤ z_n * (cellGreedyGoodCount n r ε₁ p hr0 hr1 μW idx ω : ℝ) :=
          mul_le_mul_of_nonneg_left hcnt_lb hzn_nn
      _ ≤ maxSpanningTreeWeight (cellSubgraph r ω.1 ω.2.1 ∅ k hk idx)
            (fun e ↦ edgeWeight ω.2.2 (e.map Subtype.val)) := hwalk
  let G := brggGraph r ω.1 ω.2.1
  let part : Fin n → Fin (k * k) := fun v ↦ cellOf k hk (ω.1 v)
  have hpart_cell : ∀ idx : Fin (k * k), (G.induce {v | part v = idx}).Connected := by
    intro idx
    let e : (G.induce {v | part v = idx}) ≃g cellSubgraph r ω.1 ω.2.1 ∅ k hk idx :=
      { toFun := fun v ↦ ⟨v.1, Set.notMem_empty _, v.2⟩
        invFun := fun v ↦ ⟨v.1, v.2.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact e.connected_iff.mpr (hcon idx)
  have hpart_cross : ∀ j : Fin (k * k), ∀ hj : j.1 + 1 < k * k,
      ∃ u v : Fin n, part u = j ∧ part v = ⟨j.1 + 1, hj⟩ ∧ G.Adj u v := by
    intro j hj
    have hj_sub : j.1 < k * k - 1 := by omega
    obtain ⟨u, v, hu, hv, hadj⟩ := hcross ⟨j.1, hj_sub⟩
    exact ⟨u.1, v.1, hu, hv, hadj⟩
  have hstitch := sum_maxSpanningTreeWeight_induce_le_of_chain part hpart_cell hpart_cross
    (fun e _ ↦ edgeWeight_nonneg hW e)
  have hcell_eq : ∀ idx : Fin (k * k),
      maxSpanningTreeWeight (cellSubgraph r ω.1 ω.2.1 ∅ k hk idx)
        (fun e ↦ edgeWeight ω.2.2 (e.map Subtype.val)) =
      maxSpanningTreeWeight (G.induce {v | part v = idx})
        (fun e ↦ edgeWeight ω.2.2 (e.map Subtype.val)) := by
    intro idx
    let e : (G.induce {v | part v = idx}) ≃g cellSubgraph r ω.1 ω.2.1 ∅ k hk idx :=
      { toFun := fun v ↦ ⟨v.1, Set.notMem_empty _, v.2⟩
        invFun := fun v ↦ ⟨v.1, v.2.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hmap : (G.induce {v | part v = idx}).map e.toEquiv =
        cellSubgraph r ω.1 ω.2.1 ∅ k hk idx := by
      ext a b
      rw [SimpleGraph.map_adj']
      dsimp only [e]
      constructor
      · rintro ⟨_, a', b', hab, rfl, rfl⟩
        exact hab
      · intro hab
        exact ⟨(cellSubgraph r ω.1 ω.2.1 ∅ k hk idx).ne_of_adj hab,
          ⟨a.1, a.2.2⟩, ⟨b.1, b.2.2⟩, hab, rfl, rfl⟩
    rw [← hmap, maxSpanningTreeWeight_map]
    congr 1
    ext x
    rw [Sym2.map_map]
    congr 1
  have hk2_lb : 16 / r ^ 2 ≤ ((k * k : ℕ) : ℝ) := by
    have hinv := inv_gridSideCount_bounds hr0 hr1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk_gt : 4 / r < (k : ℝ) := by
      have h1 : 4 < (k : ℝ) * r := by
        have h := (div_lt_div_iff₀ hk_pos (by norm_num)).mp hinv.2
        linarith
      exact (div_lt_iff₀ hr0).mpr (by linarith)
    push_cast
    have hkr_nn : 0 ≤ 4 / r := by positivity
    have h1 : (4 / r) ^ 2 ≤ (k : ℝ) ^ 2 := sq_le_sq' (by linarith) hk_gt.le
    linarith [show (4 / r) ^ 2 = 16 / r ^ 2 by ring,
      show (k : ℝ) * (k : ℝ) = (k : ℝ) ^ 2 by ring]
  have hq_mono : weightQuantile μW (γ * (n : ℝ) * r ^ 2 * p) ≤
      weightQuantile μW (ε₁ * (n : ℝ) * r ^ 2 * p / 3200) := by
    refine weightQuantile_mono μW (by positivity) ?_
    have h1 : γ * ((n : ℝ) * r ^ 2 * p) ≤ (ε₁ / 3200) * ((n : ℝ) * r ^ 2 * p) :=
      mul_le_mul_of_nonneg_right hγ_3200 (by positivity)
    linarith [show γ * ((n : ℝ) * r ^ 2 * p) = γ * (n : ℝ) * r ^ 2 * p by ring,
      show (ε₁ / 3200) * ((n : ℝ) * r ^ 2 * p) = ε₁ * (n : ℝ) * r ^ 2 * p / 3200 by ring]
  have hsum_lb : ((k * k : ℕ) : ℝ) * (z_n * (ε₁ * (n : ℝ) * r ^ 2 / 2400)) ≤
      maxTreeWeight r ω := by
    have hsum1 : ((k * k : ℕ) : ℝ) * (z_n * (ε₁ * (n : ℝ) * r ^ 2 / 2400)) ≤
        ∑ idx : Fin (k * k),
          maxSpanningTreeWeight (G.induce {v | part v = idx})
            (fun e ↦ edgeWeight ω.2.2 (e.map Subtype.val)) := by
      have h1 := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) ↦
        (hcell_bound idx).trans_eq (hcell_eq idx)
      calc
        ((k * k : ℕ) : ℝ) * (z_n * (ε₁ * (n : ℝ) * r ^ 2 / 2400))
          = ∑ _idx : Fin (k * k), (z_n * (ε₁ * (n : ℝ) * r ^ 2 / 2400)) := by
              simp [nsmul_eq_mul, Nat.cast_mul]
        _ ≤ ∑ idx : Fin (k * k),
              maxSpanningTreeWeight (G.induce {v | part v = idx})
                (fun e ↦ edgeWeight ω.2.2 (e.map Subtype.val)) := h1
    exact hsum1.trans hstitch
  have hzn_nn : 0 ≤ z_n := div_nonneg (weightQuantile_nonneg _ _) (by norm_num)
  have h16_lb : (16 / r ^ 2) * (z_n * (ε₁ * (n : ℝ) * r ^ 2 / 2400)) ≤
      ((k * k : ℕ) : ℝ) * (z_n * (ε₁ * (n : ℝ) * r ^ 2 / 2400)) :=
    mul_le_mul_of_nonneg_right hk2_lb (by positivity)
  have hcancel : (16 / r ^ 2) * (z_n * (ε₁ * (n : ℝ) * r ^ 2 / 2400)) =
      (ε₁ / 300) * (n : ℝ) * weightQuantile μW (ε₁ * (n : ℝ) * r ^ 2 * p / 3200) := by
    dsimp [z_n]
    field_simp [hr0.ne']
    ring
  have hfinal_q : γ * (n : ℝ) * weightQuantile μW (γ * (n : ℝ) * r ^ 2 * p) ≤
      (ε₁ / 300) * (n : ℝ) * weightQuantile μW (ε₁ * (n : ℝ) * r ^ 2 * p / 3200) := by
    calc
      γ * (n : ℝ) * weightQuantile μW (γ * (n : ℝ) * r ^ 2 * p)
        ≤ (ε₁ / 300) * (n : ℝ) * weightQuantile μW (γ * (n : ℝ) * r ^ 2 * p) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hγ_300 hn_pos.le) (weightQuantile_nonneg _ _)
      _ ≤ (ε₁ / 300) * (n : ℝ) * weightQuantile μW (ε₁ * (n : ℝ) * r ^ 2 * p / 3200) :=
          mul_le_mul_of_nonneg_left hq_mono (by positivity)
  linarith

end ProductIntegration

/-! ### 2. Lower Deviation, Lintegral, and Expectation Bounds -/

section Theorem1a

private lemma ae_nonneg_weights {n : ℕ} {p : ℝ}
    {μX : Measure Point2} [IsProbabilityMeasure μX]
    {μW : Measure ℝ} [IsProbabilityMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w) :
    ∀ᵐ ω ∂(brggMeasure n p μX μW), ∀ e : EdgeIdx n, 0 ≤ ω.2.2 e := by
  let P := brggMeasure n p μX μW
  rw [ae_all_iff]
  intro e
  have hpos_e : ∀ᵐ ω ∂P, 0 < ω.2.2 e := by
    rw [ae_iff]
    change P {ω : BRGGSample n | ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ} = 0
    rw [← measureReal_eq_zero_iff (measure_ne_top P _)]
    have mp := measurePreserving_prodAssoc_brggMeasure n p μX μW
    have hpre2 : (MeasurableEquiv.prodAssoc.symm :
        BRGGSample n ≃ᵐ ((Fin n → Point2) × (EdgeIdx n → Bool)) × (EdgeIdx n → ℝ)) ⁻¹'
        (Set.univ ×ˢ (Function.eval e ⁻¹' (Set.Ioi (0 : ℝ))ᶜ)) =
        {ω : BRGGSample n | ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ} := by
      ext ω
      change ((ω.1, ω.2.1), ω.2.2) ∈ Set.univ ×ˢ (Function.eval e ⁻¹' (Set.Ioi (0 : ℝ))ᶜ) ↔
        ω.2.2 e ∈ (Set.Ioi (0 : ℝ))ᶜ
      simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_preimage]
    rw [measureReal_def, ← hpre2,
      mp.measure_preimage
        (MeasurableSet.univ.prod
          ((measurable_pi_apply e) measurableSet_Ioi.compl)).nullMeasurableSet,
      Measure.prod_prod, measure_univ, one_mul, brggWMeasure_def,
      (MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ μW) e).measure_preimage
        measurableSet_Ioi.compl.nullMeasurableSet]
    have h0 : μW (Set.Ioi (0 : ℝ))ᶜ = 0 := ae_iff.mp hpos
    rw [h0, ENNReal.toReal_zero]
  exact hpos_e.mono fun _ h ↦ h.le

private lemma measurableSet_eventTot {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (ε₁ ε₂ : ℝ) (Vdel : Set (Fin n)) :
    MeasurableSet (eventTot r hr0 hr1 ε₁ ε₂ Vdel) := by
  have hxz : Measurable fun ω : BRGGSample n ↦ (ω.1, ω.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hcon : MeasurableSet (eventCon r hr0 hr1 Vdel) := by
    have heq : eventCon r hr0 hr1 Vdel =
        (fun ω : BRGGSample n ↦ (ω.1, ω.2.1)) ⁻¹'
          {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
            ∀ idx : Fin (gridSideCount r * gridSideCount r),
              (cellSubgraph r xz.1 xz.2 Vdel (gridSideCount r)
                (by have := four_le_gridSideCount hr0 hr1; omega) idx).Connected} := by
      ext ω
      simp [mem_eventCon]
    rw [heq]
    exact hxz (measurableSet_eventCon_xz r hr0 hr1 Vdel)
  have hcross : MeasurableSet (eventCross r hr0 hr1 Vdel) := by
    have heq : eventCross r hr0 hr1 Vdel =
        (fun ω : BRGGSample n ↦ (ω.1, ω.2.1)) ⁻¹'
          {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
            ∀ j : Fin (gridSideCount r * gridSideCount r - 1),
              ∃ u v : {v : Fin n // v ∉ Vdel},
                cellOf (gridSideCount r)
                  (by have := four_le_gridSideCount hr0 hr1; omega) (xz.1 u.1) =
                    ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
                cellOf (gridSideCount r)
                  (by have := four_le_gridSideCount hr0 hr1; omega) (xz.1 v.1) =
                    ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
                (vertexDeletedGraph r xz.1 xz.2 Vdel).Adj u v} := by
      ext ω
      simp [mem_eventCross]
    rw [heq]
    exact hxz (measurableSet_eventCross_xz r hr0 hr1 Vdel)
  rw [eventTot_def]
  exact ((measurableSet_eventVert r hr0 hr1 ε₁ ε₂ Vdel).inter hcon).inter hcross

private lemma mst_max_lower_core {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) :
    ∃ γ₀ > 0, ∃ γ₁ > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {μW : Measure ℝ}, [IsProbabilityMeasure μW] → (∀ᵐ w ∂μW, 0 < w) →
      ∀ {r p : ℝ}, 0 < r → r < 1 → 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, γ₀ < M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      (1 - Real.exp (-γ₁ * (n : ℝ) * r ^ 2 * p) ≤
        (brggMeasure n p μX μW).real
          {ω : BRGGSample n | (brggGraph r ω.1 ω.2.1).Connected ∧
            γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p) ≤
              maxTreeWeight r ω}) ∧
      ENNReal.ofReal (γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p)) ≤
        ∫⁻ ω, ENNReal.ofReal (maxTreeWeight r ω) ∂(brggMeasure n p μX μW) ∧
      (Integrable id μW →
        γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p) ≤
          ∫ ω, maxTreeWeight r ω ∂(brggMeasure n p μX μW)) := by
  obtain ⟨C₃, hC₃, M₀, hM₀, N₀, htot⟩ := exists_const_measureReal_compl_eventTot_le hε₁ hε₂
  let γ₁' : ℝ := min (C₃ / 2) (ε₁ / 3200)
  have hγ₁' : 0 < γ₁' := lt_min (half_pos hC₃) (by positivity)
  let γ₁ : ℝ := γ₁' / 2
  have hγ₁ : 0 < γ₁ := half_pos hγ₁'
  let N_req : ℕ := max N₀ 25
  let l₂ : ℝ := Real.log 2
  have hl₂ : 0 < l₂ := Real.log_pos one_lt_two
  let γ₀ : ℝ :=
    max (max M₀ ((N_req : ℝ) / l₂)) (max (3200 / (ε₁ * l₂)) (max (1600 / ε₁) (1 / γ₁')))
  have hM₀_le : M₀ ≤ γ₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hγ₀ : 0 < γ₀ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1) (hM₀.trans hM₀_le)
  refine ⟨γ₀, hγ₀, γ₁, hγ₁, ?_⟩
  intro n hn2 μX hX μW _ hpos r p hr0 hr1 hp0 hp1 M hM_gt hnrp
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  let P : Measure (BRGGSample n) := brggMeasure n p μX μW
  have hM_ge : γ₀ ≤ M := hM_gt.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge : l₂ ≤ Real.log (n : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hn2)
  have hlog_pos : 0 < Real.log (n : ℝ) := hl₂.trans_le hlog_ge
  have hr2_le : r ^ 2 ≤ 1 := by nlinarith
  have hu_le_n : (n : ℝ) * r ^ 2 * p ≤ (n : ℝ) := by
    have h1 : r ^ 2 * p ≤ 1 := by nlinarith
    nlinarith
  have hN_req_le : N_req ≤ n := by
    have hdiv : (N_req : ℝ) / l₂ ≤ γ₀ := (le_max_right _ _).trans (le_max_left _ _)
    have h1 : (N_req : ℝ) ≤ M * l₂ := by
      have hmul := mul_le_mul_of_nonneg_right (hdiv.trans hM_ge) hl₂.le
      rwa [div_mul_cancel₀ _ hl₂.ne'] at hmul
    have h2 : M * l₂ ≤ M * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_ge (hγ₀.trans hM_gt).le
    have hreal : ((N_req : ℕ) : ℝ) ≤ (n : ℝ) := h1.trans (h2.trans (hnrp.trans hu_le_n))
    exact_mod_cast hreal
  have hnN0 : N₀ ≤ n := (le_max_left _ _).trans hN_req_le
  have hn25 : 25 ≤ n := (le_max_right _ _).trans hN_req_le
  have hbig : 3200 < ε₁ * (n : ℝ) * r ^ 2 * p := by
    have hdiv : 3200 / (ε₁ * l₂) ≤ γ₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hεl₂ : 0 < ε₁ * l₂ := mul_pos hε₁ hl₂
    have hlt : 3200 / (ε₁ * l₂) < M := hdiv.trans_lt hM_gt
    have h1 : 3200 < M * (ε₁ * l₂) := (div_lt_iff₀ hεl₂).mp hlt
    have h2 : M * l₂ ≤ (n : ℝ) * r ^ 2 * p :=
      (mul_le_mul_of_nonneg_left hlog_ge (hγ₀.trans hM_gt).le).trans hnrp
    have h3 : ε₁ * (M * l₂) ≤ ε₁ * ((n : ℝ) * r ^ 2 * p) :=
      mul_le_mul_of_nonneg_left h2 hε₁.le
    linarith [show M * (ε₁ * l₂) = ε₁ * (M * l₂) by ring,
      show ε₁ * ((n : ℝ) * r ^ 2 * p) = ε₁ * (n : ℝ) * r ^ 2 * p by ring]
  have hlog : 2 * Real.log (n : ℝ) ≤ (ε₁ / 800) * (n : ℝ) * r ^ 2 * p := by
    have hdiv : 1600 / ε₁ ≤ γ₀ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have h1 : 1600 ≤ M * ε₁ := (div_le_iff₀ hε₁).mp (hdiv.trans hM_ge)
    have h2 : 2 ≤ (ε₁ / 800) * M := by linarith
    have h3 : 2 * Real.log (n : ℝ) ≤ (ε₁ / 800) * (M * Real.log (n : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right h2 hlog_pos.le
      linarith [show (ε₁ / 800) * M * Real.log (n : ℝ) =
        (ε₁ / 800) * (M * Real.log (n : ℝ)) by ring]
    have h4 : (ε₁ / 800) * (M * Real.log (n : ℝ)) ≤ (ε₁ / 800) * ((n : ℝ) * r ^ 2 * p) :=
      mul_le_mul_of_nonneg_left hnrp (by positivity)
    linarith [show (ε₁ / 800) * ((n : ℝ) * r ^ 2 * p) =
      (ε₁ / 800) * (n : ℝ) * r ^ 2 * p by ring]
  have hl₂_le : l₂ ≤ γ₁' * (n : ℝ) * r ^ 2 * p := by
    have hdiv : 1 / γ₁' ≤ γ₀ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have h1 : 1 ≤ M * γ₁' := (div_le_iff₀ hγ₁').mp (hdiv.trans hM_ge)
    have h2 : l₂ ≤ γ₁' * (M * l₂) := by
      have hm := mul_le_mul_of_nonneg_right h1 hl₂.le
      linarith [show M * γ₁' * l₂ = γ₁' * (M * l₂) by ring]
    have h3 : M * l₂ ≤ (n : ℝ) * r ^ 2 * p :=
      (mul_le_mul_of_nonneg_left hlog_ge (hγ₀.trans hM_gt).le).trans hnrp
    have h4 : γ₁' * (M * l₂) ≤ γ₁' * ((n : ℝ) * r ^ 2 * p) :=
      mul_le_mul_of_nonneg_left h3 hγ₁'.le
    linarith [show γ₁' * ((n : ℝ) * r ^ 2 * p) = γ₁' * (n : ℝ) * r ^ 2 * p by ring]
  let E_tot : Set (BRGGSample n) := eventTot r hr0 hr1 ε₁ ε₂ ∅
  let E_bad : Set (BRGGSample n) :=
    eventVert r hr0 hr1 ε₁ ε₂ ∅ ∩ badPathEvent n r ε₁ p hr0 hr1 μW
  let E_w : Set (BRGGSample n) := {ω : BRGGSample n | ∀ e : EdgeIdx n, 0 ≤ ω.2.2 e}
  let E_good : Set (BRGGSample n) := E_tot ∩ (badPathEvent n r ε₁ p hr0 hr1 μW)ᶜ ∩ E_w
  have hE_w_meas : MeasurableSet E_w := by
    have heq : E_w = ⋂ e : EdgeIdx n, (fun ω : BRGGSample n ↦ ω.2.2 e) ⁻¹' Set.Ici 0 := by
      ext ω
      simp [E_w]
    rw [heq]
    exact MeasurableSet.iInter fun e ↦
      ((measurable_pi_apply e).comp (measurable_snd.comp measurable_snd)) measurableSet_Ici
  have hE_good_meas : MeasurableSet E_good :=
    ((measurableSet_eventTot r hr0 hr1 ε₁ ε₂ ∅).inter
      (measurableSet_badPathEvent n r ε₁ p hr0 hr1 μW).compl).inter hE_w_meas
  have hcompl_sub : E_goodᶜ ⊆ E_totᶜ ∪ E_bad ∪ E_wᶜ := by
    intro ω hω
    by_cases h1 : ω ∈ E_tot
    · by_cases h2 : ω ∈ badPathEvent n r ε₁ p hr0 hr1 μW
      · left; right
        have hv : ω ∈ eventVert r hr0 hr1 ε₁ ε₂ ∅ := by
          rw [mem_eventTot] at h1
          exact h1.1.1
        exact ⟨hv, h2⟩
      · right
        intro hw
        exact hω ⟨⟨h1, h2⟩, hw⟩
    · left; left
      exact h1
  have hEw_zero : P.real E_wᶜ = 0 := by
    have hae := ae_nonneg_weights (n := n) (p := p) (μX := μX) hpos
    have h0 : P E_wᶜ = 0 := ae_iff.mp hae
    simp [measureReal_def, h0]
  have hEtot_le : P.real E_totᶜ ≤ Real.exp (-C₃ * (n : ℝ) * r ^ 2 * p) :=
    htot hnN0 hX hr0 hr1 hp0 hp1 (hM₀_le.trans hM_ge) hnrp (by simp)
  have hEbad_le : P.real E_bad ≤ Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p) :=
    measureReal_eventVert_inter_badPath_le hn25 hX hpos hr0 hr1 hp0 hp1 hbig hlog
  have hexp_half : Real.exp (-γ₁' * (n : ℝ) * r ^ 2 * p) ≤ 1 / 2 := by
    have hle_log : Real.exp (-γ₁' * (n : ℝ) * r ^ 2 * p) ≤ Real.exp (-l₂) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-l₂) = 1 / 2 := by
      dsimp [l₂]
      rw [Real.exp_neg, Real.exp_log (by norm_num), inv_eq_one_div]
    exact hle_log.trans_eq h2
  have hcompl_le : P.real E_goodᶜ ≤ Real.exp (-γ₁' * (n : ℝ) * r ^ 2 * p) := by
    have hunion1 : P.real (E_totᶜ ∪ E_bad ∪ E_wᶜ) ≤
        P.real (E_totᶜ ∪ E_bad) + P.real E_wᶜ := measureReal_union_le _ _
    have hunion2 : P.real (E_totᶜ ∪ E_bad) ≤ P.real E_totᶜ + P.real E_bad :=
      measureReal_union_le _ _
    have hmono : P.real E_goodᶜ ≤ P.real (E_totᶜ ∪ E_bad ∪ E_wᶜ) :=
      measureReal_mono hcompl_sub (measure_ne_top P _)
    have hnr2p_nn : 0 ≤ (n : ℝ) * r ^ 2 * p := by positivity
    have hγ₁'_c3 : 2 * γ₁' ≤ C₃ := by
      have := min_le_left (C₃ / 2) (ε₁ / 3200)
      linarith
    have hγ₁'_eps : 2 * γ₁' ≤ ε₁ / 800 := by
      have := min_le_right (C₃ / 2) (ε₁ / 3200)
      linarith
    have hexp_c3 : Real.exp (-C₃ * (n : ℝ) * r ^ 2 * p) ≤
        Real.exp (-2 * γ₁' * (n : ℝ) * r ^ 2 * p) := by
      refine Real.exp_le_exp.mpr ?_
      have hrew1 : -C₃ * (n : ℝ) * r ^ 2 * p = -C₃ * ((n : ℝ) * r ^ 2 * p) := by ring
      have hrew2 : -2 * γ₁' * (n : ℝ) * r ^ 2 * p =
          -(2 * γ₁') * ((n : ℝ) * r ^ 2 * p) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_right (by linarith) hnr2p_nn
    have hexp_eps : Real.exp (-(ε₁ / 800) * (n : ℝ) * r ^ 2 * p) ≤
        Real.exp (-2 * γ₁' * (n : ℝ) * r ^ 2 * p) := by
      refine Real.exp_le_exp.mpr ?_
      have hrew1 : -(ε₁ / 800) * (n : ℝ) * r ^ 2 * p =
          -(ε₁ / 800) * ((n : ℝ) * r ^ 2 * p) := by ring
      have hrew2 : -2 * γ₁' * (n : ℝ) * r ^ 2 * p =
          -(2 * γ₁') * ((n : ℝ) * r ^ 2 * p) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_right (by linarith) hnr2p_nn
    have hexp_two : 2 * Real.exp (-2 * γ₁' * (n : ℝ) * r ^ 2 * p) ≤
        Real.exp (-γ₁' * (n : ℝ) * r ^ 2 * p) := by
      have hsq : Real.exp (-2 * γ₁' * (n : ℝ) * r ^ 2 * p) =
          Real.exp (-γ₁' * (n : ℝ) * r ^ 2 * p) * Real.exp (-γ₁' * (n : ℝ) * r ^ 2 * p) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hsq]
      have h2le : 2 * Real.exp (-γ₁' * (n : ℝ) * r ^ 2 * p) ≤ 1 := by linarith
      calc
        2 * (Real.exp (-γ₁' * (n : ℝ) * r ^ 2 * p) * Real.exp (-γ₁' * (n : ℝ) * r ^ 2 * p))
          = (2 * Real.exp (-γ₁' * (n : ℝ) * r ^ 2 * p)) *
              Real.exp (-γ₁' * (n : ℝ) * r ^ 2 * p) := by ring
        _ ≤ 1 * Real.exp (-γ₁' * (n : ℝ) * r ^ 2 * p) :=
            mul_le_mul_of_nonneg_right h2le (Real.exp_nonneg _)
        _ = Real.exp (-γ₁' * (n : ℝ) * r ^ 2 * p) := one_mul _
    linarith
  have hPgood_ge : 1 - Real.exp (-γ₁' * (n : ℝ) * r ^ 2 * p) ≤ P.real E_good := by
    have hcomp := probReal_compl_eq_one_sub hE_good_meas (μ := P)
    linarith
  have hPgood_half : (1 / 2 : ℝ) ≤ P.real E_good := by linarith
  have hγ₁'_300 : γ₁' ≤ ε₁ / 300 :=
    (min_le_right (C₃ / 2) (ε₁ / 3200)).trans (by linarith)
  have hγ₁'_3200 : γ₁' ≤ ε₁ / 3200 := min_le_right _ _
  have hgood_prop : ∀ ω ∈ E_good,
      (brggGraph r ω.1 ω.2.1).Connected ∧
      γ₁' * (n : ℝ) * weightQuantile μW (γ₁' * (n : ℝ) * r ^ 2 * p) ≤ maxTreeWeight r ω := by
    intro ω hω
    refine ⟨brggGraph_connected_of_mem_eventTot_empty hω.1.1, ?_⟩
    exact lower_bound_of_good_sample hr0 hr1 hp0 hp1 hε₁ hγ₁' hγ₁'_300 hγ₁'_3200 hbig
      hω.1.1 hω.1.2 hω.2
  have hq_mono : weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p) ≤
      weightQuantile μW (γ₁' * (n : ℝ) * r ^ 2 * p) := by
    refine weightQuantile_mono μW (by positivity) ?_
    have hγ_le : γ₁ ≤ γ₁' := by dsimp [γ₁]; linarith
    have hnr2p_nn : 0 ≤ (n : ℝ) * r ^ 2 * p := by positivity
    have hmul := mul_le_mul_of_nonneg_right hγ_le hnr2p_nn
    linarith [show γ₁ * ((n : ℝ) * r ^ 2 * p) = γ₁ * (n : ℝ) * r ^ 2 * p by ring,
      show γ₁' * ((n : ℝ) * r ^ 2 * p) = γ₁' * (n : ℝ) * r ^ 2 * p by ring]
  have hc_le : γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p) ≤
      (1 / 2 : ℝ) * (γ₁' * (n : ℝ) * weightQuantile μW (γ₁' * (n : ℝ) * r ^ 2 * p)) := by
    have heq : (1 / 2 : ℝ) * (γ₁' * (n : ℝ) * weightQuantile μW (γ₁' * (n : ℝ) * r ^ 2 * p)) =
        γ₁ * (n : ℝ) * weightQuantile μW (γ₁' * (n : ℝ) * r ^ 2 * p) := by
      dsimp [γ₁]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hq_mono (by positivity)
  have hc_le' : γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p) ≤
      γ₁' * (n : ℝ) * weightQuantile μW (γ₁' * (n : ℝ) * r ^ 2 * p) := by
    have h0 : 0 ≤ γ₁' * (n : ℝ) * weightQuantile μW (γ₁' * (n : ℝ) * r ^ 2 * p) :=
      mul_nonneg (mul_nonneg hγ₁'.le hn_pos.le) (weightQuantile_nonneg _ _)
    linarith
  have hdev : 1 - Real.exp (-γ₁ * (n : ℝ) * r ^ 2 * p) ≤
      P.real {ω : BRGGSample n | (brggGraph r ω.1 ω.2.1).Connected ∧
        γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p) ≤ maxTreeWeight r ω} := by
    have hsub : E_good ⊆ {ω : BRGGSample n | (brggGraph r ω.1 ω.2.1).Connected ∧
        γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p) ≤
          maxTreeWeight r ω} := fun ω hω ↦
      ⟨(hgood_prop ω hω).1, hc_le'.trans (hgood_prop ω hω).2⟩
    have hexp_le : Real.exp (-γ₁' * (n : ℝ) * r ^ 2 * p) ≤
        Real.exp (-γ₁ * (n : ℝ) * r ^ 2 * p) := by
      refine Real.exp_le_exp.mpr ?_
      have hnr2p_nn : 0 ≤ (n : ℝ) * r ^ 2 * p := by positivity
      have h1 : γ₁ * ((n : ℝ) * r ^ 2 * p) ≤ γ₁' * ((n : ℝ) * r ^ 2 * p) :=
        mul_le_mul_of_nonneg_right (by dsimp [γ₁]; linarith) hnr2p_nn
      linarith [show γ₁ * ((n : ℝ) * r ^ 2 * p) = γ₁ * (n : ℝ) * r ^ 2 * p by ring,
        show γ₁' * ((n : ℝ) * r ^ 2 * p) = γ₁' * (n : ℝ) * r ^ 2 * p by ring]
    exact (by linarith : 1 - Real.exp (-γ₁ * (n : ℝ) * r ^ 2 * p) ≤ P.real E_good).trans
      (measureReal_mono hsub (measure_ne_top P _))
  have hlint : ENNReal.ofReal (γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p)) ≤
      ∫⁻ ω, ENNReal.ofReal (maxTreeWeight r ω) ∂P := by
    let c' : ℝ := γ₁' * (n : ℝ) * weightQuantile μW (γ₁' * (n : ℝ) * r ^ 2 * p)
    have hc'_nn : 0 ≤ c' :=
      mul_nonneg (mul_nonneg hγ₁'.le hn_pos.le) (weightQuantile_nonneg _ _)
    have hPgood_enn : ENNReal.ofReal (1 / 2 : ℝ) ≤ P E_good := by
      rw [← ofReal_measureReal (measure_ne_top P E_good)]
      exact ENNReal.ofReal_le_ofReal hPgood_half
    calc
      ENNReal.ofReal (γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p))
        ≤ ENNReal.ofReal (c' * (1 / 2 : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by dsimp [c']; linarith)
      _ = ENNReal.ofReal c' * ENNReal.ofReal (1 / 2 : ℝ) := ENNReal.ofReal_mul hc'_nn
      _ ≤ ENNReal.ofReal c' * P E_good := by gcongr
      _ = ∫⁻ _ in E_good, ENNReal.ofReal c' ∂P := (setLIntegral_const E_good _).symm
      _ ≤ ∫⁻ ω in E_good, ENNReal.ofReal (maxTreeWeight r ω) ∂P :=
          setLIntegral_mono' hE_good_meas fun ω hω ↦ ENNReal.ofReal_le_ofReal (hgood_prop ω hω).2
      _ ≤ ∫⁻ ω, ENNReal.ofReal (maxTreeWeight r ω) ∂P := setLIntegral_le_lintegral _ _
  refine ⟨hdev, hlint, ?_⟩
  intro hint
  have hfi : Integrable (maxTreeWeight r) P :=
    integrable_maxTreeWeight (n := n) (p := p) (r := r) hpos hint
  have hf_nn : 0 ≤ᵐ[P] maxTreeWeight r :=
    (ae_nonneg_weights (n := n) (p := p) (μX := μX) hpos).mono fun _ hW ↦
      maxTreeWeight_nonneg hW
  have hint_eq := ofReal_integral_eq_lintegral_ofReal hfi hf_nn
  have hint_nn : 0 ≤ ∫ ω, maxTreeWeight r ω ∂P := integral_nonneg_of_ae hf_nn
  rw [← hint_eq, ENNReal.ofReal_le_ofReal_iff hint_nn] at hlint
  exact hlint

/-- High-probability connectivity and lower deviation bound for the maximum spanning tree weight
of a BRGG with bounded square vertex density and positive i.i.d. edge weights. -/
theorem thm_mst_max_lower_deviation {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) :
    ∃ γ₀ > 0, ∃ γ₁ > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {μW : Measure ℝ}, [IsProbabilityMeasure μW] → (∀ᵐ w ∂μW, 0 < w) →
      ∀ {r p : ℝ}, 0 < r → r < 1 → 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, γ₀ < M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      1 - Real.exp (-γ₁ * (n : ℝ) * r ^ 2 * p) ≤
        (brggMeasure n p μX μW).real
          {ω : BRGGSample n | (brggGraph r ω.1 ω.2.1).Connected ∧
            γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p) ≤
              maxTreeWeight r ω} := by
  obtain ⟨γ₀, hγ₀, γ₁, hγ₁, h⟩ := mst_max_lower_core hε₁ hε₂
  refine ⟨γ₀, hγ₀, γ₁, hγ₁, ?_⟩
  intro n hn μX hX μW _ hpos r p hr0 hr1 hp0 hp1 M hM hnrp
  exact (h hn hX hpos hr0 hr1 hp0 hp1 hM hnrp).1

/-- Lower bound on the extended nonnegative Lebesgue integral of the maximum spanning tree weight
of a BRGG, valid without assuming integrability of the edge-weight distribution. -/
theorem thm_mst_max_lower_lintegral {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) :
    ∃ γ₀ > 0, ∃ γ₁ > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {μW : Measure ℝ}, [IsProbabilityMeasure μW] → (∀ᵐ w ∂μW, 0 < w) →
      ∀ {r p : ℝ}, 0 < r → r < 1 → 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, γ₀ < M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      ENNReal.ofReal (γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p)) ≤
        ∫⁻ ω, ENNReal.ofReal (maxTreeWeight r ω) ∂(brggMeasure n p μX μW) := by
  obtain ⟨γ₀, hγ₀, γ₁, hγ₁, h⟩ := mst_max_lower_core hε₁ hε₂
  refine ⟨γ₀, hγ₀, γ₁, hγ₁, ?_⟩
  intro n hn μX hX μW _ hpos r p hr0 hr1 hp0 hp1 M hM hnrp
  exact (h hn hX hpos hr0 hr1 hp0 hp1 hM hnrp).2.1

/-- Lower bound on the expected maximum spanning tree weight of a BRGG under an integrable
positive edge-weight distribution. -/
theorem thm_mst_max_lower_expectation {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) :
    ∃ γ₀ > 0, ∃ γ₁ > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {μW : Measure ℝ}, [IsProbabilityMeasure μW] → (∀ᵐ w ∂μW, 0 < w) →
      Integrable id μW →
      ∀ {r p : ℝ}, 0 < r → r < 1 → 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, γ₀ < M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p) ≤
        ∫ ω, maxTreeWeight r ω ∂(brggMeasure n p μX μW) := by
  obtain ⟨γ₀, hγ₀, γ₁, hγ₁, h⟩ := mst_max_lower_core hε₁ hε₂
  refine ⟨γ₀, hγ₀, γ₁, hγ₁, ?_⟩
  intro n hn μX hX μW _ hpos hint r p hr0 hr1 hp0 hp1 M hM hnrp
  exact (h hn hX hpos hr0 hr1 hp0 hp1 hM hnrp).2.2 hint

/-- Combined lower deviation, `lintegral`, and integrable expectation lower bounds for the
maximum spanning tree weight of a BRGG with bounded square vertex density and positive i.i.d.
edge weights. -/
theorem thm_mst_max_lower {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) :
    ∃ γ₀ > 0, ∃ γ₁ > 0,
      ∀ {n : ℕ}, 2 ≤ n →
      ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {μW : Measure ℝ}, [IsProbabilityMeasure μW] → (∀ᵐ w ∂μW, 0 < w) →
      ∀ {r p : ℝ}, 0 < r → r < 1 → 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, γ₀ < M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      (1 - Real.exp (-γ₁ * (n : ℝ) * r ^ 2 * p) ≤
        (brggMeasure n p μX μW).real
          {ω : BRGGSample n | (brggGraph r ω.1 ω.2.1).Connected ∧
            γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p) ≤
              maxTreeWeight r ω}) ∧
      ENNReal.ofReal (γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p)) ≤
        ∫⁻ ω, ENNReal.ofReal (maxTreeWeight r ω) ∂(brggMeasure n p μX μW) ∧
      (Integrable id μW →
        γ₁ * (n : ℝ) * weightQuantile μW (γ₁ * (n : ℝ) * r ^ 2 * p) ≤
          ∫ ω, maxTreeWeight r ω ∂(brggMeasure n p μX μW)) :=
  mst_max_lower_core hε₁ hε₂

end Theorem1a

end Papers.arxiv_2608_08529

end
