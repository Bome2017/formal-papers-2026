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

public import Papers.arxiv_2608_08529.Model

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product-Measure Decoupling and Grid Cell Occupancy Bounds

This module establishes the `(X, Z)` vs. `W` product-measure decoupling and the high-probability
sub-square vertex occupancy event `eventVert` (`E_vert(Vdel)`) from Section 2 of Ghurumuruhan
Ganesan, *Maximum Spanning Trees of Random Geometric Graphs With Independent Edge Weights*
(`arXiv:2608.08529v1`):

* **Product-measure decoupling (`brggXZMeasure`, `brggWMeasure`, `brggMeasure_real_preimage_xz`,
  `brggMeasure_real_preimage_x`, `integral_indicator_xz_mul_weight`)**: exact factorization of
  probabilities and expectations coupling `(X, Z)`-measurable events with `W`-measurable
  functionals.
* **Cell occupancy (`cellCount`, `eventVert`, `exists_const_measureReal_compl_eventVert_le`,
  eqs. `\eqref{e_vert_i_def}`–`\eqref{e_vert_est}`)**: every vertex lies in `unitSquare` and every
  grid sub-square `cellSquare` contains between `ε₁ * n * r² / 100` and `2 * ε₂ * n * r²` vertices
  outside `Vdel`, with failure probability `≤ exp (-C₁ * n * r²)`.

## Main declarations

* `Papers.arxiv_2608_08529.brggXZMeasure`, `Papers.arxiv_2608_08529.brggWMeasure`,
  `Papers.arxiv_2608_08529.brggMeasure_real_preimage_xz`,
  `Papers.arxiv_2608_08529.brggMeasure_real_preimage_x`,
  `Papers.arxiv_2608_08529.integral_indicator_xz_mul_weight`,
  `Papers.arxiv_2608_08529.measurable_brggGraph`.
* `Papers.arxiv_2608_08529.cellCount`, `Papers.arxiv_2608_08529.measurable_cellCount`,
  `Papers.arxiv_2608_08529.HasBoundedSquareDensity.measureReal_cellOf_eq`,
  `Papers.arxiv_2608_08529.eventVert`, `Papers.arxiv_2608_08529.measurableSet_eventVert`,
  `Papers.arxiv_2608_08529.measureReal_cellCount_bad_le`,
  `Papers.arxiv_2608_08529.exists_const_measureReal_compl_eventVert_le`.

## Source correspondence

* Section 2 proof of Theorem 1(a) (eqs. `\eqref{e_vert_i_def}`–`\eqref{e_vert_est}`):
  `cellCount`, `eventVert`, `measureReal_cellCount_bad_le`,
  `exists_const_measureReal_compl_eventVert_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

/-! ### 1. Product-Measure Decoupling Between `(X, Z)` and `W` -/

section ProductDecoupling

/-- The marginal measure of `brggMeasure n p μX μW` on `(X, Z)` coordinates. -/
noncomputable def brggXZMeasure (n : ℕ) (p : ℝ) (μX : Measure Point2) :
    Measure ((Fin n → Point2) × (EdgeIdx n → Bool)) :=
  (Measure.pi fun _ : Fin n ↦ μX).prod
    (Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p)

/-- Unfolding lemma for `brggXZMeasure`. -/
theorem brggXZMeasure_def (n : ℕ) (p : ℝ) (μX : Measure Point2) :
    brggXZMeasure n p μX =
      (Measure.pi fun _ : Fin n ↦ μX).prod
        (Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p) :=
  (rfl)

/-- The marginal measure of `brggMeasure n p μX μW` on edge weights `W`. -/
noncomputable def brggWMeasure (n : ℕ) (μW : Measure ℝ) :
    Measure (EdgeIdx n → ℝ) :=
  Measure.pi fun _ : EdgeIdx n ↦ μW

/-- Unfolding lemma for `brggWMeasure`. -/
theorem brggWMeasure_def (n : ℕ) (μW : Measure ℝ) :
    brggWMeasure n μW = Measure.pi fun _ : EdgeIdx n ↦ μW :=
  (rfl)

instance instIsProbabilityMeasureBrggXZMeasure (n : ℕ) (p : ℝ) (μX : Measure Point2)
    [IsProbabilityMeasure μX] : IsProbabilityMeasure (brggXZMeasure n p μX) := by
  dsimp [brggXZMeasure]
  infer_instance

instance instIsProbabilityMeasureBrggWMeasure (n : ℕ) (μW : Measure ℝ)
    [IsProbabilityMeasure μW] : IsProbabilityMeasure (brggWMeasure n μW) := by
  dsimp [brggWMeasure]
  infer_instance

/-- Reassociating `(Fin n → Point2) × (EdgeIdx n → Bool) × (EdgeIdx n → ℝ)` into
`((Fin n → Point2) × (EdgeIdx n → Bool)) × (EdgeIdx n → ℝ)` is measure-preserving from
`brggMeasure n p μX μW` to `(brggXZMeasure n p μX).prod (brggWMeasure n μW)`. -/
theorem measurePreserving_prodAssoc_brggMeasure (n : ℕ) (p : ℝ) (μX : Measure Point2)
    (μW : Measure ℝ) [IsProbabilityMeasure μW] :
    MeasurePreserving MeasurableEquiv.prodAssoc.symm (brggMeasure n p μX μW)
      ((brggXZMeasure n p μX).prod (brggWMeasure n μW)) :=
  (MeasureTheory.measurePreserving_prodAssoc _ _ _).symm MeasurableEquiv.prodAssoc

/-- Any measurable set `E` in `(X, Z)` coordinates has the same measure under `brggMeasure` as
under `brggXZMeasure`. -/
theorem brggMeasure_real_preimage_xz (n : ℕ) (p : ℝ) (μX : Measure Point2) (μW : Measure ℝ)
    [IsProbabilityMeasure μW]
    {E : Set ((Fin n → Point2) × (EdgeIdx n → Bool))} (hE : MeasurableSet E) :
    (brggMeasure n p μX μW).real {ω | (ω.1, ω.2.1) ∈ E} = (brggXZMeasure n p μX).real E := by
  have mp := measurePreserving_prodAssoc_brggMeasure n p μX μW
  have hpre : (MeasurableEquiv.prodAssoc.symm :
      BRGGSample n ≃ᵐ ((Fin n → Point2) × (EdgeIdx n → Bool)) × (EdgeIdx n → ℝ)) ⁻¹'
      (E ×ˢ Set.univ) = {ω | (ω.1, ω.2.1) ∈ E} := by
    ext ω
    change ((ω.1, ω.2.1), ω.2.2) ∈ E ×ˢ Set.univ ↔ (ω.1, ω.2.1) ∈ E
    simp only [Set.mem_prod, Set.mem_univ, and_true]
  rw [measureReal_def, ← hpre, mp.measure_preimage (hE.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]

/-- Any measurable set `E` in `X` coordinates has the same measure under `brggMeasure` as under
`Measure.pi (fun _ : Fin n ↦ μX)`. -/
theorem brggMeasure_real_preimage_x (n : ℕ) (p : ℝ) (μX : Measure Point2) (μW : Measure ℝ)
    [IsProbabilityMeasure μW]
    {E : Set (Fin n → Point2)} (hE : MeasurableSet E) :
    (brggMeasure n p μX μW).real {ω | ω.1 ∈ E} =
      (Measure.pi fun _ : Fin n ↦ μX).real E := by
  have heq : {ω : BRGGSample n | ω.1 ∈ E} =
      {ω : BRGGSample n | (ω.1, ω.2.1) ∈ E ×ˢ Set.univ} := by
    ext ω
    simp
  rw [heq, brggMeasure_real_preimage_xz n p μX μW (hE.prod MeasurableSet.univ)]
  simp [brggXZMeasure, measureReal_def, Measure.prod_prod]

/-- Expectation of `1_{(ω.1, ω.2.1) ∈ E} * g ω.2.2` under `brggMeasure` factors as
`(brggXZMeasure n p μX).real E * ∫ W, g W ∂brggWMeasure n μW`. -/
theorem integral_indicator_xz_mul_weight (n : ℕ) (p : ℝ) (μX : Measure Point2) (μW : Measure ℝ)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μW]
    {E : Set ((Fin n → Point2) × (EdgeIdx n → Bool))} (hE : MeasurableSet E)
    (g : (EdgeIdx n → ℝ) → ℝ) :
    ∫ ω, Set.indicator {ω : BRGGSample n | (ω.1, ω.2.1) ∈ E} (fun ω ↦ g ω.2.2) ω
        ∂brggMeasure n p μX μW =
      (brggXZMeasure n p μX).real E * ∫ W, g W ∂brggWMeasure n μW := by
  let e : BRGGSample n ≃ᵐ ((Fin n → Point2) × (EdgeIdx n → Bool)) × (EdgeIdx n → ℝ) :=
    MeasurableEquiv.prodAssoc.symm
  have mp := measurePreserving_prodAssoc_brggMeasure n p μX μW
  have hcomp :
      (fun p : ((Fin n → Point2) × (EdgeIdx n → Bool)) × (EdgeIdx n → ℝ) ↦
        Set.indicator (E ×ˢ Set.univ) (fun q ↦ g q.2) p) ∘ e =
      Set.indicator {ω : BRGGSample n | (ω.1, ω.2.1) ∈ E} (fun ω ↦ g ω.2.2) := by
    ext ω
    change Set.indicator (E ×ˢ Set.univ) (fun q ↦ g q.2) ((ω.1, ω.2.1), ω.2.2) =
      Set.indicator {ω : BRGGSample n | (ω.1, ω.2.1) ∈ E} (fun ω ↦ g ω.2.2) ω
    by_cases h : (ω.1, ω.2.1) ∈ E <;> simp [h]
  rw [← hcomp]
  dsimp only [Function.comp_def]
  rw [mp.integral_comp e.measurableEmbedding]
  have heq : (fun q : ((Fin n → Point2) × (EdgeIdx n → Bool)) × (EdgeIdx n → ℝ) ↦
      Set.indicator (E ×ˢ Set.univ) (fun p ↦ g p.2) q) =
      fun q ↦ E.indicator (fun _ ↦ (1 : ℝ)) q.1 * g q.2 := by
    ext ⟨xz, W⟩
    by_cases hxz : xz ∈ E <;> simp [hxz]
  rw [heq, integral_prod_mul, integral_indicator_const (1 : ℝ) hE]
  simp [smul_eq_mul]

/-- The map `xz ↦ brggGraph r xz.1 xz.2` is measurable into the finite discrete space
`SimpleGraph (Fin n)`. -/
theorem measurable_brggGraph (n : ℕ) (r : ℝ) :
    @Measurable _ (SimpleGraph (Fin n)) _ (⊤ : MeasurableSpace (SimpleGraph (Fin n)))
      (fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦ brggGraph r xz.1 xz.2) := by
  classical
  let _ : MeasurableSpace (SimpleGraph (Fin n)) := ⊤
  intro S _
  have hS : S = ⋃ G ∈ S, ({G} : Set (SimpleGraph (Fin n))) := (Set.biUnion_of_singleton S).symm
  rw [hS, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.toFinite S).countable fun G _ ↦ ?_
  have hG : (fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦ brggGraph r xz.1 xz.2) ⁻¹' {G} =
      ⋂ (u : Fin n) (v : Fin n),
        if G.Adj u v then
          {xz | (brggGraph r xz.1 xz.2).Adj u v}
        else
          {xz | (brggGraph r xz.1 xz.2).Adj u v}ᶜ := by
    ext ⟨X, Z⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, SimpleGraph.ext_iff,
      funext_iff, eq_iff_iff]
    refine forall_congr' fun u ↦ forall_congr' fun v ↦ ?_
    by_cases hadj : G.Adj u v <;> simp [hadj]
  rw [hG]
  refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
  have hadj_meas : MeasurableSet {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
      (brggGraph r xz.1 xz.2).Adj u v} := by
    by_cases huv : u = v
    · subst huv
      have hempty : {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
          (brggGraph r xz.1 xz.2).Adj u u} = ∅ := by
        ext xz
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, brggGraph_adj, ne_eq,
          not_true_eq_false, IsEmpty.exists_iff]
      rw [hempty]; exact MeasurableSet.empty
    · have heq : {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
          (brggGraph r xz.1 xz.2).Adj u v} =
          {xz : (Fin n → Point2) × (EdgeIdx n → Bool) | Dist.dist (xz.1 u) (xz.1 v) < r} ∩
            {xz : (Fin n → Point2) × (EdgeIdx n → Bool) |
              xz.2 ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true} := by
        ext ⟨X, Z⟩
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, brggGraph_adj_of_ne r X Z huv]
      rw [heq]
      have hdist : Measurable fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦
          Dist.dist (xz.1 u) (xz.1 v) :=
        ((measurable_pi_apply u).comp measurable_fst).dist
          ((measurable_pi_apply v).comp measurable_fst)
      have hz : Measurable fun xz : (Fin n → Point2) × (EdgeIdx n → Bool) ↦
          xz.2 ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ :=
        (measurable_pi_apply _).comp measurable_snd
      exact (measurableSet_lt hdist measurable_const).inter (hz (measurableSet_singleton true))
  split_ifs
  · exact hadj_meas
  · exact hadj_meas.compl

end ProductDecoupling

/-! ### 2. Cell Vertex Counts and `eventVert` -/

section CellOccupancy

/-- Number of vertices outside `Vdel` lying in grid sub-square `idx`. -/
noncomputable def cellCount {n : ℕ} (Vdel : Set (Fin n)) (k : ℕ) (hk : 0 < k)
    (idx : Fin (k * k)) (X : Fin n → Point2) : ℕ :=
  let _ := Classical.decPred fun v : Fin n ↦ v ∉ Vdel ∧ cellOf k hk (X v) = idx
  (Finset.univ.filter fun v : Fin n ↦ v ∉ Vdel ∧ cellOf k hk (X v) = idx).card

/-- Unfolding lemma for `cellCount`. -/
theorem cellCount_def {n : ℕ} (Vdel : Set (Fin n)) (k : ℕ) (hk : 0 < k)
    (idx : Fin (k * k)) (X : Fin n → Point2) :
    cellCount Vdel k hk idx X =
      let _ := Classical.decPred fun v : Fin n ↦ v ∉ Vdel ∧ cellOf k hk (X v) = idx
      (Finset.univ.filter fun v : Fin n ↦ v ∉ Vdel ∧ cellOf k hk (X v) = idx).card :=
  (rfl)

/-- `cellCount Vdel k hk idx` is measurable on `Fin n → Point2`. -/
theorem measurable_cellCount {n : ℕ} (Vdel : Set (Fin n)) (k : ℕ) (hk : 0 < k)
    (idx : Fin (k * k)) : Measurable (cellCount Vdel k hk idx) := by
  classical
  have hfun : cellCount Vdel k hk idx = fun X ↦
      ∑ v : Fin n, if v ∉ Vdel ∧ cellOf k hk (X v) = idx then (1 : ℕ) else 0 := by
    ext X
    rw [cellCount_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp
  rw [hfun]
  refine Finset.measurable_sum Finset.univ fun v _ ↦ ?_
  by_cases hv : v ∈ Vdel
  · simp [hv]
  · have hset : {X : Fin n → Point2 | v ∉ Vdel ∧ cellOf k hk (X v) = idx} =
        (fun X : Fin n → Point2 ↦ cellOf k hk (X v)) ⁻¹' {idx} := by
      ext X
      simp [hv]
    exact Measurable.ite
      (hset ▸ ((measurable_cellOf hk).comp (measurable_pi_apply v)) (measurableSet_singleton idx))
      measurable_const measurable_const

/-- Under `HasBoundedSquareDensity μX ε₁ ε₂`, the `μX`-probability that `cellOf k hk x = idx`
equals `μX.real (cellSquare k idx)`. -/
theorem HasBoundedSquareDensity.measureReal_cellOf_eq {μX : Measure Point2} {ε₁ ε₂ : ℝ}
    (hX : HasBoundedSquareDensity μX ε₁ ε₂) {k : ℕ} (hk : 0 < k) (idx : Fin (k * k)) :
    μX.real {x : Point2 | cellOf k hk x = idx} = μX.real (cellSquare k idx) := by
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  have hcompl : μX.real unitSquareᶜ = 0 := by
    have h1 := hX.measureReal_unitSquare
    have h2 := measureReal_add_measureReal_compl measurableSet_unitSquare (μ := μX)
    rw [probReal_univ] at h2
    linarith
  have hsub1 : cellSquare k idx ⊆ {x : Point2 | cellOf k hk x = idx} :=
    fun x hx ↦ cellOf_eq_of_mem hk hx
  have hsub2 : {x : Point2 | cellOf k hk x = idx} ⊆ cellSquare k idx ∪ unitSquareᶜ := by
    intro x hx
    by_cases hxU : x ∈ unitSquare
    · left
      have hmem := mem_cellSquare_cellOf hk hxU
      rwa [hx] at hmem
    · exact Or.inr hxU
  have hle1 : μX.real (cellSquare k idx) ≤ μX.real {x : Point2 | cellOf k hk x = idx} :=
    measureReal_mono hsub1 (measure_ne_top μX _)
  have hle2 : μX.real {x : Point2 | cellOf k hk x = idx} ≤ μX.real (cellSquare k idx) := by
    calc
      μX.real {x : Point2 | cellOf k hk x = idx}
        ≤ μX.real (cellSquare k idx ∪ unitSquareᶜ) := measureReal_mono hsub2 (measure_ne_top μX _)
      _ ≤ μX.real (cellSquare k idx) + μX.real unitSquareᶜ := measureReal_union_le _ _
      _ = μX.real (cellSquare k idx) := by linarith
  linarith

/-- Event `E_vert(Vdel)`: every vertex lies in `unitSquare` and every grid sub-square `idx`
contains between `ε₁ * n * r² / 100` and `2 * ε₂ * n * r²` vertices outside `Vdel`
(cf. eq. `\eqref{e_vert_i_def}`). -/
noncomputable def eventVert {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (ε₁ ε₂ : ℝ)
    (Vdel : Set (Fin n)) : Set (BRGGSample n) :=
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  {ω | (∀ v : Fin n, ω.1 v ∈ unitSquare) ∧
    ∀ idx : Fin (k * k),
      ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel k hk idx ω.1 : ℝ) ∧
        (cellCount Vdel k hk idx ω.1 : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2}

/-- Unfolding lemma for `eventVert`. -/
theorem eventVert_def {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (ε₁ ε₂ : ℝ)
    (Vdel : Set (Fin n)) :
    eventVert r hr0 hr1 ε₁ ε₂ Vdel =
      let k := gridSideCount r
      have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
      {ω | (∀ v : Fin n, ω.1 v ∈ unitSquare) ∧
        ∀ idx : Fin (k * k),
          ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel k hk idx ω.1 : ℝ) ∧
            (cellCount Vdel k hk idx ω.1 : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2} :=
  (rfl)

/-- Membership characterization for `eventVert`. -/
@[simp, grind =]
theorem mem_eventVert {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (ε₁ ε₂ : ℝ)
    (Vdel : Set (Fin n)) (ω : BRGGSample n) :
    ω ∈ eventVert r hr0 hr1 ε₁ ε₂ Vdel ↔
      (∀ v : Fin n, ω.1 v ∈ unitSquare) ∧
      ∀ idx : Fin (gridSideCount r * gridSideCount r),
        ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel (gridSideCount r)
          (by have := four_le_gridSideCount hr0 hr1; omega) idx ω.1 : ℝ) ∧
          (cellCount Vdel (gridSideCount r)
            (by have := four_le_gridSideCount hr0 hr1; omega) idx ω.1 : ℝ) ≤
            2 * ε₂ * (n : ℝ) * r ^ 2 :=
  Iff.rfl

/-- `eventVert` is measurable on `BRGGSample n`. -/
theorem measurableSet_eventVert {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (ε₁ ε₂ : ℝ)
    (Vdel : Set (Fin n)) : MeasurableSet (eventVert r hr0 hr1 ε₁ ε₂ Vdel) := by
  rw [eventVert_def]
  dsimp only
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter fun v : Fin n ↦
    measurable_fst ((measurable_pi_apply v) measurableSet_unitSquare)).inter
    (MeasurableSet.iInter fun idx : Fin (gridSideCount r * gridSideCount r) ↦ ?_)
  have hm : Measurable fun ω : BRGGSample n ↦
      (cellCount Vdel (gridSideCount r) (by have := four_le_gridSideCount hr0 hr1; omega)
        idx ω.1 : ℝ) :=
    measurable_from_top.comp ((measurable_cellCount Vdel _ _ idx).comp measurable_fst)
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

private lemma cellCount_eq_sum_indicator {n : ℕ} (Vdel : Set (Fin n)) (k : ℕ) (hk : 0 < k)
    (idx : Fin (k * k)) (X : Fin n → Point2) [Fintype {v : Fin n // v ∉ Vdel}] :
    (cellCount Vdel k hk idx X : ℝ) =
      ∑ v : {v : Fin n // v ∉ Vdel},
        Set.indicator {x : Point2 | cellOf k hk x = idx} (fun _ ↦ (1 : ℝ)) (X v.1) := by
  classical
  have hsum :
      (∑ v : {v : Fin n // v ∉ Vdel},
        Set.indicator {x : Point2 | cellOf k hk x = idx} (fun _ ↦ (1 : ℝ)) (X v.1)) =
      ∑ v ∈ Finset.univ.filter fun v : Fin n ↦ v ∉ Vdel,
        Set.indicator {x : Point2 | cellOf k hk x = idx} (fun _ ↦ (1 : ℝ)) (X v) :=
    (Finset.sum_subtype (Finset.univ.filter fun v : Fin n ↦ v ∉ Vdel)
      (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun v ↦ Set.indicator {x : Point2 | cellOf k hk x = idx} (fun _ ↦ (1 : ℝ)) (X v))).symm
  rw [hsum, Finset.sum_filter, cellCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ Vdel
  · simp [hv]
  · by_cases hc : cellOf k hk (X v) = idx <;> simp [hv, hc]

/-- Single-cell concentration bound for `cellCount` when `Vdel.ncard ≤ 2` and `4 ≤ n`. -/
theorem measureReal_cellCount_bad_le {n : ℕ} (hn : 4 ≤ n)
    {μX : Measure Point2} {ε₁ ε₂ : ℝ} (hX : HasBoundedSquareDensity μX ε₁ ε₂)
    {μW : Measure ℝ} [IsProbabilityMeasure μW]
    {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {Vdel : Set (Fin n)} (hVdel : Vdel.ncard ≤ 2)
    (idx : Fin (gridSideCount r * gridSideCount r)) :
    let k := gridSideCount r
    have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
    (brggMeasure n p μX μW).real {ω : BRGGSample n |
      ¬ (ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel k hk idx ω.1 : ℝ) ∧
        (cellCount Vdel k hk idx ω.1 : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2)} ≤
      2 * Real.exp (-(1 / 16 : ℝ) * (ε₁ * (n : ℝ) * r ^ 2 / 50)) := by
  classical
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  let P_X : Measure (Fin n → Point2) := Measure.pi fun _ : Fin n ↦ μX
  let A : Set Point2 := {x : Point2 | cellOf k hk x = idx}
  have hAm : MeasurableSet A := (measurable_cellOf hk) (measurableSet_singleton idx)
  let g : Point2 → ℝ := Set.indicator A (fun _ ↦ 1)
  have hgm : Measurable g := measurable_const.indicator hAm
  have hmeas_ev : MeasurableSet {X : Fin n → Point2 |
      ¬ (ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel k hk idx X : ℝ) ∧
        (cellCount Vdel k hk idx X : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2)} := by
    have hm : Measurable fun X : Fin n → Point2 ↦ (cellCount Vdel k hk idx X : ℝ) :=
      measurable_from_top.comp (measurable_cellCount Vdel k hk idx)
    exact ((measurableSet_le measurable_const hm).inter
      (measurableSet_le hm measurable_const)).compl
  change (brggMeasure n p μX μW).real {ω : BRGGSample n | ω.1 ∈ {X : Fin n → Point2 |
      ¬ (ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel k hk idx X : ℝ) ∧
        (cellCount Vdel k hk idx X : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2)}} ≤ _
  rw [brggMeasure_real_preimage_x n p μX μW hmeas_ev]
  let S : {v : Fin n // v ∉ Vdel} → (Fin n → Point2) → ℝ := fun v X ↦ g (X v.1)
  have h_indep : iIndepFun S P_X :=
    (iIndepFun_pi (fun _ ↦ hgm.aemeasurable)).precomp Subtype.val_injective
  have hS_meas : ∀ v, Measurable (S v) := fun v ↦ hgm.comp (measurable_pi_apply v.1)
  have h01 : ∀ v, ∀ᵐ X ∂P_X, S v X ∈ Set.Icc (0 : ℝ) 1 := by
    intro v
    refine ae_of_all _ fun X ↦ ?_
    by_cases hmem : X v.1 ∈ A <;> simp [S, g, hmem]
  have hmean_each : ∀ v : {v : Fin n // v ∉ Vdel}, ∫ X, S v X ∂P_X = μX.real A := by
    intro v
    have mp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μX) v.1
    change ∫ X, g (X v.1) ∂P_X = μX.real A
    rw [← integral_map (measurable_pi_apply v.1).aemeasurable hgm.aestronglyMeasurable, mp.map_eq]
    simp [g, integral_indicator_const (1 : ℝ) hAm]
  have hcard_ge : n ≤ 2 * Fintype.card {v : Fin n // v ∉ Vdel} := by
    have hcomp :
        Fintype.card {v : Fin n // v ∉ Vdel} + (Finset.univ.filter (· ∈ Vdel)).card = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype]
      exact Nat.sub_add_cancel (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin n))
    have hfilter_le : (Finset.univ.filter (· ∈ Vdel)).card ≤ 2 := by
      have heq : ((Finset.univ.filter (· ∈ Vdel) : Finset (Fin n)) : Set (Fin n)) = Vdel := by
        ext v; simp
      rw [← Set.ncard_coe_finset, heq]
      exact hVdel
    omega
  have hq_bounds := hX.measureReal_cellSquare_bounds hr0 hr1 idx
  have hq_eq : μX.real A = μX.real (cellSquare k idx) := hX.measureReal_cellOf_eq hk idx
  set θ : ℝ := ∑ v : {v : Fin n // v ∉ Vdel}, ∫ X, S v X ∂P_X
  have hθ_eq : θ = (Fintype.card {v : Fin n // v ∉ Vdel} : ℝ) * μX.real A := by
    simp [θ, hmean_each]
  have hε₁ : 0 < ε₁ := hX.ε₁_pos
  have hε₂ : 0 < ε₂ := hε₁.trans_le hX.ε₁_le_ε₂
  have hθ_lo : ε₁ * (n : ℝ) * r ^ 2 / 50 ≤ θ := by
    have hn2 : (n : ℝ) / 2 ≤ (Fintype.card {v : Fin n // v ∉ Vdel} : ℝ) := by
      have hcast : (n : ℝ) ≤ 2 * (Fintype.card {v : Fin n // v ∉ Vdel} : ℝ) := by
        exact_mod_cast hcard_ge
      linarith
    calc
      ε₁ * (n : ℝ) * r ^ 2 / 50 = ((n : ℝ) / 2) * (ε₁ * r ^ 2 / 25) := by ring
      _ ≤ (Fintype.card {v : Fin n // v ∉ Vdel} : ℝ) * μX.real A :=
          mul_le_mul hn2 (hq_eq ▸ hq_bounds.1) (by positivity) (Nat.cast_nonneg _)
      _ = θ := hθ_eq.symm
  have hθ_hi : θ ≤ ε₂ * (n : ℝ) * r ^ 2 := by
    have hcard_le : (Fintype.card {v : Fin n // v ∉ Vdel} : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast
        (Fintype.card_subtype_le fun v : Fin n ↦ v ∉ Vdel).trans_eq (Fintype.card_fin n)
    calc
      θ = (Fintype.card {v : Fin n // v ∉ Vdel} : ℝ) * μX.real A := hθ_eq
      _ ≤ (n : ℝ) * (ε₂ * r ^ 2 / 16) :=
          mul_le_mul hcard_le (hq_eq ▸ hq_bounds.2) measureReal_nonneg (Nat.cast_nonneg _)
      _ ≤ ε₂ * (n : ℝ) * r ^ 2 := by
          have : 0 ≤ ε₂ * (n : ℝ) * r ^ 2 := by positivity
          linarith [show (n : ℝ) * (ε₂ * r ^ 2 / 16) = (ε₂ * (n : ℝ) * r ^ 2) / 16 by ring]
  have hsub : {X : Fin n → Point2 |
      ¬ (ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel k hk idx X : ℝ) ∧
        (cellCount Vdel k hk idx X : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2)} ⊆
      {X : Fin n → Point2 | θ * (1 / 2 : ℝ) ≤ |∑ v, S v X - θ|} := by
    intro X hXbad
    simp only [Set.mem_ofPred_eq] at hXbad ⊢
    rw [cellCount_eq_sum_indicator Vdel k hk idx X] at hXbad
    change ¬ (ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ ∑ v, S v X ∧
      ∑ v, S v X ≤ 2 * ε₂ * (n : ℝ) * r ^ 2) at hXbad
    have hθ0 : 0 ≤ θ :=
      Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hprod0 : 0 ≤ ε₂ * (n : ℝ) * r ^ 2 := by positivity
    rw [le_abs]
    by_cases hlow : ∑ v, S v X < ε₁ * (n : ℝ) * r ^ 2 / 100
    · right
      linarith
    · push Not at hlow
      have hhi : 2 * ε₂ * (n : ℝ) * r ^ 2 < ∑ v, S v X := by
        by_contra hle
        push Not at hle
        exact hXbad ⟨hlow, hle⟩
      left
      linarith
  have hconc := measureReal_abs_sum_sub_ge_le h_indep hS_meas h01
    (by norm_num : (0 : ℝ) < 1 / 2) (le_refl (1 / 2 : ℝ))
  have hexp_mono : 2 * Real.exp (-((1 / 2 : ℝ) ^ 2 / 4) * θ) ≤
      2 * Real.exp (-(1 / 16 : ℝ) * (ε₁ * (n : ℝ) * r ^ 2 / 50)) := by
    have harg : -((1 / 2 : ℝ) ^ 2 / 4) * θ ≤ -(1 / 16 : ℝ) * (ε₁ * (n : ℝ) * r ^ 2 / 50) := by
      linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
  exact (measureReal_mono hsub (measure_ne_top P_X _)).trans (hconc.trans hexp_mono)

/-- Exponential tail bound for `(eventVert r hr0 hr1 ε₁ ε₂ Vdel)ᶜ` (`\eqref{e_vert_est}`). -/
theorem exists_const_measureReal_compl_eventVert_le {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ C₁ > 0, ∃ M₀ ≥ (1 : ℝ), ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∀ {μX : Measure Point2}, HasBoundedSquareDensity μX ε₁ ε₂ →
      ∀ {μW : Measure ℝ}, [IsProbabilityMeasure μW] →
      ∀ {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1), 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, M₀ ≤ M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      ∀ {Vdel : Set (Fin n)}, Vdel.ncard ≤ 2 →
      (brggMeasure n p μX μW).real (eventVert r hr0 hr1 ε₁ ε₂ Vdel)ᶜ ≤
        Real.exp (-C₁ * (n : ℝ) * r ^ 2) := by
  classical
  let C₁ : ℝ := ε₁ / 1600
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  let M₀ : ℝ := max 1 (2 / C₁)
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  refine ⟨C₁, hC₁, M₀, hM₀, 50, ?_⟩
  intro n hn μX hX μW _ r p hr0 hr1 hp0 hp1 M hM hnrp Vdel hVdel
  have hprobX : IsProbabilityMeasure μX := hX.isProb
  have hn4 : 4 ≤ n := by omega
  have hn50 : (50 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hM1 : 1 ≤ M := hM₀.trans hM
  have hM_c1 : 2 / C₁ ≤ M := (le_max_right _ _).trans hM
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hinv := inv_gridSideCount_bounds hr0 hr1
  have hk_le : (k : ℝ) ≤ 5 / r := by
    have h1 : r * (k : ℝ) < 5 := by
      have h := (div_lt_div_iff₀ (by norm_num) hk_pos).mp hinv.1
      linarith
    exact (le_div_iff₀ hr0).mpr (by linarith)
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    have hexp3 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have hn4_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  have hnr2_ge_1 : 1 ≤ (n : ℝ) * r ^ 2 := by
    have hnrp1 : 1 ≤ (n : ℝ) * r ^ 2 * p := by nlinarith
    nlinarith [show 0 ≤ (n : ℝ) * r ^ 2 by positivity]
  have hk2_le_25n : ((k * k : ℕ) : ℝ) ≤ 25 * (n : ℝ) := by
    push_cast
    have hk2_r2 : (k : ℝ) * (k : ℝ) * r ^ 2 ≤ 25 := by
      have h1 : (k : ℝ) * r ≤ 5 := (le_div_iff₀ hr0).mp hk_le
      have hkr0 : 0 ≤ (k : ℝ) * r := by positivity
      have hsq : (k : ℝ) * (k : ℝ) * r ^ 2 = ((k : ℝ) * r) ^ 2 := by ring
      nlinarith
    nlinarith
  have huniv_unit : ∀ v : Fin n, (brggMeasure n p μX μW).real {ω | ω.1 v ∉ unitSquare} = 0 := by
    intro v
    have hcompl0 : μX.real unitSquareᶜ = 0 := by
      have h1 := hX.measureReal_unitSquare
      have h2 := measureReal_add_measureReal_compl measurableSet_unitSquare (μ := μX)
      rw [probReal_univ] at h2
      linarith
    have hpre : {ω : BRGGSample n | ω.1 v ∉ unitSquare} =
        {ω : BRGGSample n | ω.1 ∈ ((fun X : Fin n → Point2 ↦ X v) ⁻¹' unitSquareᶜ)} := rfl
    rw [hpre, brggMeasure_real_preimage_x n p μX μW
      (measurable_pi_apply v measurableSet_unitSquare.compl)]
    have mp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μX) v
    rw [measureReal_def, mp.measure_preimage measurableSet_unitSquare.compl.nullMeasurableSet,
      ← measureReal_def, hcompl0]
  have hcompl_sub : (eventVert r hr0 hr1 ε₁ ε₂ Vdel)ᶜ ⊆
      (⋃ v : Fin n, {ω | ω.1 v ∉ unitSquare}) ∪
      (⋃ idx : Fin (k * k), {ω | ¬ (ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel k hk idx ω.1 : ℝ) ∧
        (cellCount Vdel k hk idx ω.1 : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2)}) := by
    intro ω hω
    simp only [eventVert, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall,
      Set.mem_union, Set.mem_iUnion] at hω ⊢
    rcases hω with ⟨v, hv⟩ | ⟨idx, hidx⟩
    · exact Or.inl ⟨v, hv⟩
    · exact Or.inr ⟨idx, hidx⟩
  have hcell_bound : ∀ idx : Fin (k * k),
      (brggMeasure n p μX μW).real {ω : BRGGSample n |
        ¬ (ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel k hk idx ω.1 : ℝ) ∧
          (cellCount Vdel k hk idx ω.1 : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2)} ≤
        2 * Real.exp (-(1 / 16 : ℝ) * (ε₁ * (n : ℝ) * r ^ 2 / 50)) :=
    fun idx ↦ measureReal_cellCount_bad_le hn4 hX hr0 hr1 hVdel idx
  have hexp_split : 2 * Real.exp (-(1 / 16 : ℝ) * (ε₁ * (n : ℝ) * r ^ 2 / 50)) =
      2 * Real.exp (-C₁ * (n : ℝ) * r ^ 2) * Real.exp (-C₁ * (n : ℝ) * r ^ 2) := by
    rw [mul_assoc (2 : ℝ), ← Real.exp_add]
    congr 2
    dsimp [C₁]
    ring
  have h50_le : 50 * (n : ℝ) * Real.exp (-C₁ * (n : ℝ) * r ^ 2) ≤ 1 := by
    have hc1m : 2 ≤ C₁ * M := (div_le_iff₀ hC₁).mp hM_c1 |>.trans_eq (mul_comm M C₁)
    have hnr2_ge_u : (n : ℝ) * r ^ 2 * p ≤ (n : ℝ) * r ^ 2 := by
      nlinarith [show 0 ≤ (n : ℝ) * r ^ 2 by positivity]
    have hlog_le : 2 * Real.log (n : ℝ) ≤ C₁ * (n : ℝ) * r ^ 2 := by
      have h1 : 2 * Real.log (n : ℝ) ≤ C₁ * M * Real.log (n : ℝ) := by nlinarith
      have h2 : C₁ * (M * Real.log (n : ℝ)) ≤ C₁ * ((n : ℝ) * r ^ 2) :=
        mul_le_mul_of_nonneg_left (hnrp.trans hnr2_ge_u) hC₁.le
      linarith
    have hexp_le : Real.exp (-C₁ * (n : ℝ) * r ^ 2) ≤ ((n : ℝ) * (n : ℝ))⁻¹ := by
      have harg : -C₁ * (n : ℝ) * r ^ 2 ≤ -(Real.log (n : ℝ) + Real.log (n : ℝ)) := by linarith
      calc
        Real.exp (-C₁ * (n : ℝ) * r ^ 2)
          ≤ Real.exp (-(Real.log (n : ℝ) + Real.log (n : ℝ))) := Real.exp_le_exp.mpr harg
        _ = (Real.exp (Real.log (n : ℝ) + Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
        _ = (Real.exp (Real.log (n : ℝ)) * Real.exp (Real.log (n : ℝ)))⁻¹ := by rw [Real.exp_add]
        _ = ((n : ℝ) * (n : ℝ))⁻¹ := by rw [Real.exp_log hn_pos]
    calc
      50 * (n : ℝ) * Real.exp (-C₁ * (n : ℝ) * r ^ 2)
        ≤ 50 * (n : ℝ) * ((n : ℝ) * (n : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 50 / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ 1 := (div_le_one hn_pos).mpr hn50
  calc
    (brggMeasure n p μX μW).real (eventVert r hr0 hr1 ε₁ ε₂ Vdel)ᶜ
      ≤ (brggMeasure n p μX μW).real ((⋃ v : Fin n, {ω | ω.1 v ∉ unitSquare}) ∪
          (⋃ idx : Fin (k * k), {ω |
            ¬ (ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel k hk idx ω.1 : ℝ) ∧
              (cellCount Vdel k hk idx ω.1 : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2)})) :=
        measureReal_mono hcompl_sub (measure_ne_top _ _)
    _ ≤ (brggMeasure n p μX μW).real (⋃ v : Fin n, {ω | ω.1 v ∉ unitSquare}) +
          (brggMeasure n p μX μW).real (⋃ idx : Fin (k * k), {ω |
            ¬ (ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel k hk idx ω.1 : ℝ) ∧
              (cellCount Vdel k hk idx ω.1 : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2)}) :=
        measureReal_union_le _ _
    _ ≤ (∑ v : Fin n, (brggMeasure n p μX μW).real {ω | ω.1 v ∉ unitSquare}) +
          ∑ idx : Fin (k * k), (brggMeasure n p μX μW).real {ω |
            ¬ (ε₁ * (n : ℝ) * r ^ 2 / 100 ≤ (cellCount Vdel k hk idx ω.1 : ℝ) ∧
              (cellCount Vdel k hk idx ω.1 : ℝ) ≤ 2 * ε₂ * (n : ℝ) * r ^ 2)} :=
        add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)
    _ ≤ ((k * k : ℕ) : ℝ) * (2 * Real.exp (-(1 / 16 : ℝ) * (ε₁ * (n : ℝ) * r ^ 2 / 50))) := by
        simp_rw [huniv_unit, Finset.sum_const_zero, zero_add]
        exact (Finset.sum_le_sum fun idx _ ↦ hcell_bound idx).trans (by simp)
    _ ≤ (25 * (n : ℝ)) *
          (2 * Real.exp (-C₁ * (n : ℝ) * r ^ 2) * Real.exp (-C₁ * (n : ℝ) * r ^ 2)) := by
        rw [hexp_split]
        exact mul_le_mul_of_nonneg_right hk2_le_25n (by positivity)
    _ = (50 * (n : ℝ) * Real.exp (-C₁ * (n : ℝ) * r ^ 2)) * Real.exp (-C₁ * (n : ℝ) * r ^ 2) := by
        ring
    _ ≤ 1 * Real.exp (-C₁ * (n : ℝ) * r ^ 2) :=
        mul_le_mul_of_nonneg_right h50_le (Real.exp_nonneg _)
    _ = Real.exp (-C₁ * (n : ℝ) * r ^ 2) := one_mul _

end CellOccupancy

end Papers.arxiv_2608_08529

end
