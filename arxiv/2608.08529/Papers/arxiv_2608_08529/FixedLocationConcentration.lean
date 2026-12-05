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

public import Papers.arxiv_2608_08529.FixedLocationModel

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Fixed-Location Connectivity and Degree Concentration Bounds

This module proves exponential failure-probability upper bounds for the cell-connectivity event
`eventTotFixed` (`E_con(Vdel) ∩ E_cross(Vdel)`) and vertex-degree concentration event
`eventNeiFixed` on `BRGGFixedSample n` under deterministic grid regularity `IsRegularVertexConfig`,
supporting the remark following **Theorem 2** (`max_wt_mst15.tex:661`) of Ghurumuruhan Ganesan,
*Maximum Spanning Trees of Random Geometric Graphs With Independent Edge Weights*
(`arXiv:2608.08529v1`).

## Main declarations

* `Papers.arxiv_2608_08529.eventTotFixed`,
  `Papers.arxiv_2608_08529.connected_of_mem_eventTotFixed`,
  `Papers.arxiv_2608_08529.brggGraph_connected_of_mem_eventTotFixed_empty`,
  `Papers.arxiv_2608_08529.exists_const_measureReal_compl_eventTotFixed_le`: fixed-location
  connectivity concentration bound.
* `Papers.arxiv_2608_08529.eventNeiFixed`,
  `Papers.arxiv_2608_08529.edgeCount_le_of_mem_eventNeiFixed`,
  `Papers.arxiv_2608_08529.exists_const_measureReal_compl_eventNeiFixed_le`: fixed-location
  degree concentration and edge-count bound.

## Source correspondence

* Section 2 remark following Theorem 2 (`max_wt_mst15.tex:661`): fixed-location connectivity and
  degree concentration prerequisites for `FixedLocationVariance.lean`.

## Formalization Notes

* None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal Function Topology

namespace Papers.arxiv_2608_08529

/-! ### 3. Fixed-Location Connectivity and Degree Concentration Bounds -/

section FixedConcentration

/-- Fixed-location cell connectivity and cross-edge event `E_con(Vdel) ∩ E_cross(Vdel)` on
`BRGGFixedSample n`. -/
noncomputable def eventTotFixed {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (Vdel : Set (Fin n)) (X : Fin n → Point2) : Set (BRGGFixedSample n) :=
  {zw | (X, zw.1, fun _ : EdgeIdx n ↦ (0 : ℝ)) ∈
    eventCon r hr0 hr1 Vdel ∩ eventCross r hr0 hr1 Vdel}

/-- Unfolding lemma for `eventTotFixed`. -/
theorem eventTotFixed_def {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (Vdel : Set (Fin n)) (X : Fin n → Point2) :
    eventTotFixed r hr0 hr1 Vdel X =
      {zw | (X, zw.1, fun _ : EdgeIdx n ↦ (0 : ℝ)) ∈
        eventCon r hr0 hr1 Vdel ∩ eventCross r hr0 hr1 Vdel} :=
  (rfl)

/-- Edge-state coordinate projection of `eventTotFixed r hr0 hr1 Vdel X`. -/
noncomputable def eventTotFixedZ {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (Vdel : Set (Fin n)) (X : Fin n → Point2) : Set (EdgeIdx n → Bool) :=
  {Z | (X, Z, fun _ : EdgeIdx n ↦ (0 : ℝ)) ∈
    eventCon r hr0 hr1 Vdel ∩ eventCross r hr0 hr1 Vdel}

/-- Unfolding lemma for `eventTotFixedZ`. -/
theorem eventTotFixedZ_def {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (Vdel : Set (Fin n)) (X : Fin n → Point2) :
    eventTotFixedZ r hr0 hr1 Vdel X =
      {Z | (X, Z, fun _ : EdgeIdx n ↦ (0 : ℝ)) ∈
        eventCon r hr0 hr1 Vdel ∩ eventCross r hr0 hr1 Vdel} :=
  (rfl)

/-- Membership characterization for `eventTotFixed`. -/
theorem mem_eventTotFixed {n : ℕ} {r : ℝ} {hr0 : 0 < r} {hr1 : r < 1}
    {Vdel : Set (Fin n)} {X : Fin n → Point2} {zw : BRGGFixedSample n} :
    zw ∈ eventTotFixed r hr0 hr1 Vdel X ↔
      (∀ idx : Fin (gridSideCount r * gridSideCount r),
        (cellSubgraph r X zw.1 Vdel (gridSideCount r)
          (by have := four_le_gridSideCount hr0 hr1; omega) idx).Connected) ∧
      ∀ j : Fin (gridSideCount r * gridSideCount r - 1),
        ∃ u v : {v : Fin n // v ∉ Vdel},
          cellOf (gridSideCount r)
            (by have := four_le_gridSideCount hr0 hr1; omega) (X u.1) =
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
          cellOf (gridSideCount r)
            (by have := four_le_gridSideCount hr0 hr1; omega) (X v.1) =
            ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
          (vertexDeletedGraph r X zw.1 Vdel).Adj u v := by
  simp only [eventTotFixed, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_eventCon, mem_eventCross]

/-- Membership characterization for `eventTotFixedZ`. -/
theorem mem_eventTotFixedZ {n : ℕ} {r : ℝ} {hr0 : 0 < r} {hr1 : r < 1}
    {Vdel : Set (Fin n)} {X : Fin n → Point2} {Z : EdgeIdx n → Bool} :
    Z ∈ eventTotFixedZ r hr0 hr1 Vdel X ↔
      (∀ idx : Fin (gridSideCount r * gridSideCount r),
        (cellSubgraph r X Z Vdel (gridSideCount r)
          (by have := four_le_gridSideCount hr0 hr1; omega) idx).Connected) ∧
      ∀ j : Fin (gridSideCount r * gridSideCount r - 1),
        ∃ u v : {v : Fin n // v ∉ Vdel},
          cellOf (gridSideCount r)
            (by have := four_le_gridSideCount hr0 hr1; omega) (X u.1) =
            ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
          cellOf (gridSideCount r)
            (by have := four_le_gridSideCount hr0 hr1; omega) (X v.1) =
            ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
          (vertexDeletedGraph r X Z Vdel).Adj u v := by
  simp only [eventTotFixedZ, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_eventCon, mem_eventCross]

/-- Measurability of `eventTotFixedZ r hr0 hr1 Vdel X`. -/
theorem measurableSet_eventTotFixedZ {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (Vdel : Set (Fin n)) (X : Fin n → Point2) :
    MeasurableSet (eventTotFixedZ r hr0 hr1 Vdel X) := by
  let k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  let T : Set (SimpleGraph (Fin n)) :=
    {G | (∀ idx : Fin (k * k),
        (G.induce {v : Fin n | v ∉ Vdel ∧ cellOf k hk (X v) = idx}).Connected) ∧
      ∀ j : Fin (k * k - 1),
        ∃ u v : {v : Fin n // v ∉ Vdel},
          cellOf k hk (X u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
          cellOf k hk (X v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
          (G.induce {v : Fin n | v ∉ Vdel}).Adj u v}
  have heq : eventTotFixedZ r hr0 hr1 Vdel X = (fun Z ↦ brggGraph r X Z) ⁻¹' T := by
    ext Z
    rw [mem_eventTotFixedZ]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, cellSubgraph_def, vertexDeletedGraph_def]
    rfl
  rw [heq]
  exact ((measurable_brggGraph n r).comp (measurable_const.prodMk measurable_id))
    (t := T) trivial

/-- Measurability of `eventTotFixed r hr0 hr1 Vdel X`. -/
theorem measurableSet_eventTotFixed {n : ℕ} (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (Vdel : Set (Fin n)) (X : Fin n → Point2) :
    MeasurableSet (eventTotFixed r hr0 hr1 Vdel X) := by
  have heq : eventTotFixed r hr0 hr1 Vdel X =
      (fun zw : BRGGFixedSample n ↦ zw.1) ⁻¹' eventTotFixedZ r hr0 hr1 Vdel X :=
    rfl
  rw [heq]
  exact measurable_fst (measurableSet_eventTotFixedZ r hr0 hr1 Vdel X)

/-- On `eventTotFixed r hr0 hr1 Vdel X` under `IsRegularVertexConfig`, `vertexDeletedGraph` is
connected. -/
theorem connected_of_mem_eventTotFixed {n : ℕ} {r ε₁ ε₂ : ℝ} {hr0 : 0 < r} {hr1 : r < 1}
    {Vdel : Set (Fin n)} {X : Fin n → Point2} {zw : BRGGFixedSample n}
    (hreg : IsRegularVertexConfig r ε₁ ε₂ hr0 hr1 X) (hVdel : Vdel.ncard ≤ 2)
    (hcard4 : 4 ≤ ε₁ * (n : ℝ) * r ^ 2 / 100)
    (hzw : zw ∈ eventTotFixed r hr0 hr1 Vdel X) :
    (vertexDeletedGraph r X zw.1 Vdel).Connected := by
  have hreg' := (isRegularVertexConfig_def r ε₁ ε₂ hr0 hr1 X).mp hreg
  have hmem : (X, zw.1, fun _ : EdgeIdx n ↦ (0 : ℝ)) ∈
      eventTot r hr0 hr1 (ε₁ / 2) ε₂ Vdel := by
    rw [mem_eventTot, mem_eventVert]
    dsimp only
    have hcon_cross : (X, zw.1, fun _ : EdgeIdx n ↦ (0 : ℝ)) ∈ eventCon r hr0 hr1 Vdel ∧
        (X, zw.1, fun _ : EdgeIdx n ↦ (0 : ℝ)) ∈ eventCross r hr0 hr1 Vdel := hzw
    refine ⟨⟨⟨hreg'.1, fun idx ↦ ?_⟩, hcon_cross.1⟩, hcon_cross.2⟩
    have hidx := cellCount_bounds_of_regular hreg hVdel hcard4 idx
    exact ⟨by linarith [hidx.1], hidx.2⟩
  exact @connected_of_mem_eventTot n r hr0 hr1 (ε₁ / 2) ε₂ Vdel (X, zw.1, fun _ ↦ 0) hmem

/-- On `eventTotFixed r hr0 hr1 ∅ X` under `IsRegularVertexConfig`, `brggGraph r X zw.1` is
connected. -/
theorem brggGraph_connected_of_mem_eventTotFixed_empty {n : ℕ} {r ε₁ ε₂ : ℝ}
    {hr0 : 0 < r} {hr1 : r < 1} {X : Fin n → Point2} {zw : BRGGFixedSample n}
    (hreg : IsRegularVertexConfig r ε₁ ε₂ hr0 hr1 X)
    (hzw : zw ∈ eventTotFixed r hr0 hr1 ∅ X) :
    (brggGraph r X zw.1).Connected := by
  have hreg' := (isRegularVertexConfig_def r ε₁ ε₂ hr0 hr1 X).mp hreg
  have hmem : (X, zw.1, fun _ : EdgeIdx n ↦ (0 : ℝ)) ∈ eventTot r hr0 hr1 ε₁ ε₂ ∅ := by
    rw [mem_eventTot, mem_eventVert]
    dsimp only
    have hcon_cross : (X, zw.1, fun _ : EdgeIdx n ↦ (0 : ℝ)) ∈ eventCon r hr0 hr1 ∅ ∧
        (X, zw.1, fun _ : EdgeIdx n ↦ (0 : ℝ)) ∈ eventCross r hr0 hr1 ∅ := hzw
    exact ⟨⟨⟨hreg'.1, hreg'.2⟩, hcon_cross.1⟩, hcon_cross.2⟩
  exact @brggGraph_connected_of_mem_eventTot_empty n r hr0 hr1 ε₁ ε₂ (X, zw.1, fun _ ↦ 0) hmem

private lemma small_exp_bound_aux {ε₁ ε₂ a_exp nr2p : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (ha_eq : a_exp = ε₁ * nr2p / 400) (ha_pos : 0 < a_exp)
    (hlog_half : Real.log (4 * Real.exp 1 * ε₂ / (ε₁ / 400)) ≤ a_exp / 2) :
    Real.exp 1 * (2 * ε₂ * nr2p) * Real.exp (-a_exp) ≤ 1 / 2 := by
  set b : ℝ := 2 * Real.exp 1 * ε₂
  have hb_pos : 0 < b := by positivity
  have hpre_eq : Real.exp 1 * (2 * ε₂ * nr2p) = (b / (ε₁ / 400)) * a_exp := by
    dsimp [b]
    rw [ha_eq]
    field_simp [hε₁.ne']
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have ha_le : Real.log a_exp ≤ a_exp / 2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha_pos zero_lt_two)
    rw [Real.log_div ha_pos.ne' two_ne_zero] at h
    linarith
  have hpos1 : 0 < 2 * b / (ε₁ / 400) := by positivity
  have hlog_bound : Real.log (2 * (b / (ε₁ / 400)) * a_exp) ≤ a_exp := by
    have hmul_eq : 2 * (b / (ε₁ / 400)) * a_exp = (2 * b / (ε₁ / 400)) * a_exp := by ring
    rw [hmul_eq, Real.log_mul hpos1.ne' ha_pos.ne']
    have h2b_eq : 2 * b / (ε₁ / 400) = 4 * Real.exp 1 * ε₂ / (ε₁ / 400) := by
      dsimp [b]; ring
    rw [h2b_eq]
    linarith
  have hpos_lhs : 0 < 2 * (b / (ε₁ / 400)) * a_exp := by positivity
  have hexp_le := Real.exp_le_exp.mpr hlog_bound
  rw [Real.exp_log hpos_lhs] at hexp_le
  rw [hpre_eq, Real.exp_neg]
  rw [mul_inv_le_iff₀ (Real.exp_pos a_exp)]
  linarith

/-- Exponential tail bound for `(eventTotFixed r hr0 hr1 Vdel X)ᶜ` when `X` satisfies
`IsRegularVertexConfig` and `Vdel.ncard ≤ 2`. -/
theorem exists_const_measureReal_compl_eventTotFixed_le {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) :
    ∃ C_tot > 0, ∃ M₀ ≥ (1 : ℝ), ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∀ {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1), 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, M₀ ≤ M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      ∀ {X : Fin n → Point2}, IsRegularVertexConfig r ε₁ ε₂ hr0 hr1 X →
      ∀ {Vdel : Set (Fin n)}, Vdel.ncard ≤ 2 →
      ∀ {μW : Measure ℝ} [IsProbabilityMeasure μW],
      (brggFixedMeasure n p μW).real (eventTotFixed r hr0 hr1 Vdel X)ᶜ ≤
        Real.exp (-C_tot * (n : ℝ) * r ^ 2 * p) := by
  classical
  have hε₂_pos : 0 < ε₂ := hε₁.trans_le hε₂
  obtain ⟨C_tot, hC_tot_eq⟩ : ∃ C_tot : ℝ, C_tot = min (ε₁ / 1600) ((ε₁ / 200) ^ 2 / 2) :=
    ⟨_, rfl⟩
  have hC_tot : 0 < C_tot := by rw [hC_tot_eq]; exact lt_min (by positivity) (by positivity)
  have hC_tot_le1 : C_tot ≤ ε₁ / 1600 := by rw [hC_tot_eq]; exact min_le_left _ _
  have hC_tot_le2 : C_tot ≤ (ε₁ / 200) ^ 2 / 2 := by rw [hC_tot_eq]; exact min_le_right _ _
  obtain ⟨M_small, hM_small_eq⟩ : ∃ M_small : ℝ, M_small =
      max 1 (800 / ε₁ * max 0 (Real.log (4 * Real.exp 1 * ε₂ / (ε₁ / 400)))) := ⟨_, rfl⟩
  obtain ⟨M₀, hM₀_eq⟩ : ∃ M₀ : ℝ, M₀ =
      max 1 (max M_small (max (800 / ε₁) (4 / C_tot))) := ⟨_, rfl⟩
  have hM₀ : 1 ≤ M₀ := by rw [hM₀_eq]; exact le_max_left _ _
  let N_tot : ℕ := max 50 (Nat.ceil (100 * 3 * ε₂ + 25) + 1)
  refine ⟨C_tot, hC_tot, M₀, hM₀, N_tot, ?_⟩
  intro n hn r p hr0 hr1 hp0 hp1 M hM hnrp X hreg Vdel hVdel μW _
  have hreg' := (isRegularVertexConfig_def r ε₁ ε₂ hr0 hr1 X).mp hreg
  set k := gridSideCount r
  have hk : 0 < k := by have := four_le_gridSideCount hr0 hr1; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn50 : (50 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_left 50 (Nat.ceil (100 * 3 * ε₂ + 25) + 1)).trans hn
  have hn_big : 100 * 3 * ε₂ + 25 ≤ (n : ℝ) := by
    have hceil : Nat.ceil (100 * 3 * ε₂ + 25) + 1 ≤ n :=
      (le_max_right 50 (Nat.ceil (100 * 3 * ε₂ + 25) + 1)).trans hn
    have h1 : (Nat.ceil (100 * 3 * ε₂ + 25) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_succ _).trans hceil
    exact (Nat.le_ceil _).trans h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    exact Real.exp_one_lt_d9.le.trans (by linarith)
  have hM_small : M_small ≤ M := by
    rw [hM₀_eq] at hM; exact (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hM_800 : 800 / ε₁ ≤ M := by
    rw [hM₀_eq] at hM
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hM)
  have hM_C : 4 / C_tot ≤ M := by
    rw [hM₀_eq] at hM
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hM)
  have hcard4 : 4 ≤ ε₁ * (n : ℝ) * r ^ 2 / 100 := by
    have h1 : 800 ≤ ε₁ * M := (div_le_iff₀ hε₁).mp hM_800 |>.trans_eq (mul_comm _ _)
    have h2 : M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 :=
      hnrp.trans (mul_le_of_le_one_right (by positivity) hp1)
    have h3 : 800 ≤ ε₁ * ((n : ℝ) * r ^ 2) := by
      have h4 := mul_le_mul_of_nonneg_left h2 hε₁.le
      nlinarith only [h1, h4, hlog1, hε₁]
    linarith only [h3]
  have hcnt := fun idx ↦ cellCount_bounds_of_regular hreg hVdel hcard4 idx
  let μZ : Measure (EdgeIdx n → Bool) := Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p
  have hμZ_prob : IsProbabilityMeasure μZ := by dsimp [μZ]; infer_instance
  have hpre : (eventTotFixed r hr0 hr1 Vdel X)ᶜ =
      (eventTotFixedZ r hr0 hr1 Vdel X)ᶜ ×ˢ Set.univ := by
    ext zw; simp [eventTotFixed, eventTotFixedZ]
  rw [measureReal_def, hpre, brggFixedMeasure_def, Measure.prod_prod, measure_univ, mul_one,
    ← measureReal_def]
  have hZ_indep : iIndepFun (fun e (Z : EdgeIdx n → Bool) ↦ Z e) μZ :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hZp : ∀ e : EdgeIdx n, μZ.real {Z | Z e = true} = p := fun e ↦ by
    have mp := MeasureTheory.measurePreserving_eval (fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p) e
    change μZ.real (Function.eval e ⁻¹' {true}) = p
    rw [measureReal_def, mp.measure_preimage (measurableSet_singleton true).nullMeasurableSet,
      ← measureReal_def, bernoulliBoolMeasure_real_true hp0.le hp1]
  obtain ⟨a_exp, ha_eq⟩ : ∃ a_exp : ℝ, a_exp = ε₁ * ((n : ℝ) * r ^ 2 * p) / 400 := ⟨_, rfl⟩
  have ha_ge2 : 2 ≤ a_exp := by
    have h1 : 800 ≤ ε₁ * M := (div_le_iff₀ hε₁).mp hM_800 |>.trans_eq (mul_comm _ _)
    have h2 := mul_le_mul_of_nonneg_left hnrp hε₁.le
    rw [ha_eq]
    nlinarith only [h1, h2, hlog1]
  have ha_pos : 0 < a_exp := by linarith
  have hlog_half : Real.log (4 * Real.exp 1 * ε₂ / (ε₁ / 400)) ≤ a_exp / 2 := by
    have h1 : (800 / ε₁) * max 0 (Real.log (4 * Real.exp 1 * ε₂ / (ε₁ / 400))) ≤ M := by
      rw [hM_small_eq] at hM_small; exact (le_max_right _ _).trans hM_small
    have h2 : (800 / ε₁) * max 0 (Real.log (4 * Real.exp 1 * ε₂ / (ε₁ / 400))) * Real.log (n : ℝ) ≤
        M * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h3 : 800 * max 0 (Real.log (4 * Real.exp 1 * ε₂ / (ε₁ / 400))) * Real.log (n : ℝ) ≤
        ε₁ * ((n : ℝ) * r ^ 2 * p) := by
      have h4 := mul_le_mul_of_nonneg_left (h2.trans hnrp) hε₁.le
      have hcancel : ε₁ * ((800 / ε₁) * max 0 (Real.log (4 * Real.exp 1 * ε₂ / (ε₁ / 400))) *
          Real.log (n : ℝ)) =
          800 * max 0 (Real.log (4 * Real.exp 1 * ε₂ / (ε₁ / 400))) * Real.log (n : ℝ) := by
        field_simp [hε₁.ne']
      linarith
    have hmul1 : 800 * max 0 (Real.log (4 * Real.exp 1 * ε₂ / (ε₁ / 400))) ≤
        800 * max 0 (Real.log (4 * Real.exp 1 * ε₂ / (ε₁ / 400))) * Real.log (n : ℝ) :=
      le_mul_of_one_le_right (by positivity) hlog1
    have hmax_le : max 0 (Real.log (4 * Real.exp 1 * ε₂ / (ε₁ / 400))) ≤ a_exp / 2 := by
      rw [ha_eq]; linarith
    exact (le_max_right 0 _).trans hmax_le
  have hsmall : Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) * p * Real.exp (-a_exp) ≤ 1 / 2 := by
    have h := small_exp_bound_aux hε₁ hε₂_pos ha_eq ha_pos hlog_half
    linarith [show Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) * p * Real.exp (-a_exp) =
      Real.exp 1 * (2 * ε₂ * ((n : ℝ) * r ^ 2 * p)) * Real.exp (-a_exp) by ring]
  have hsub : (eventTotFixedZ r hr0 hr1 Vdel X)ᶜ ⊆
      (⋃ idx : Fin (k * k),
        {Z : EdgeIdx n → Bool | ¬ (cellSubgraph r X Z Vdel k hk idx).Connected}) ∪
      (⋃ j : Fin (k * k - 1), {Z : EdgeIdx n → Bool |
        ¬ ∃ u v : {v : Fin n // v ∉ Vdel},
          cellOf k hk (X u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
          cellOf k hk (X v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
          (vertexDeletedGraph r X Z Vdel).Adj u v}) := by
    intro Z hZ
    rw [Set.mem_compl_iff, mem_eventTotFixedZ, not_and_or] at hZ
    rcases hZ with hcon | hcross
    · rw [not_forall] at hcon; exact Or.inl (Set.mem_iUnion.mpr hcon)
    · rw [not_forall] at hcross; exact Or.inr (Set.mem_iUnion.mpr hcross)
  have hcell_bound : ∀ idx : Fin (k * k),
      μZ.real {Z : EdgeIdx n → Bool | ¬ (cellSubgraph r X Z Vdel k hk idx).Connected} ≤
        2 * Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) * Real.exp (-a_exp) := by
    intro idx
    let Vidx := {v : Fin n // v ∉ Vdel ∧ cellOf k hk (X v) = idx}
    have hcard_eq : Fintype.card Vidx = cellCount Vdel k hk idx X := by
      rw [cellCount_def, Fintype.card_subtype]; congr 2
    have hcnt_idx := hcnt idx
    rw [← hcard_eq] at hcnt_idx
    have hcard2_nat : 2 ≤ Fintype.card Vidx := by
      have : (2 : ℝ) ≤ (Fintype.card Vidx : ℝ) := by linarith [hcnt_idx.1]
      exact_mod_cast this
    let emb : {e : Sym2 Vidx // ¬ e.IsDiag} → EdgeIdx n := fun e ↦
      ⟨e.1.map Subtype.val, by
        rcases e with ⟨s, hs⟩
        induction s using Sym2.inductionOn with
        | _ a b =>
          simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hs ⊢
          exact fun hval ↦ hs (Subtype.ext hval)⟩
    have hemb_inj : Function.Injective emb := fun e₁ e₂ h ↦
      Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
    have hgraph_eq : ∀ Z : EdgeIdx n → Bool,
        cellSubgraph r X Z Vdel k hk idx = edgeGraph (fun e ↦ Z (emb e)) := fun Z ↦ by
      ext a b
      simp only [cellSubgraph_adj, brggGraph_adj, edgeGraph_adj, emb, Sym2.map_mk]
      constructor
      · rintro ⟨huv, _, hz⟩; exact ⟨fun h ↦ huv (congrArg Subtype.val h), hz⟩
      · rintro ⟨hab, hz⟩
        have huv : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
        have ha_cell : X a.1 ∈ cellSquare k idx := by
          have h := mem_cellSquare_cellOf hk (hreg'.1 a.1); rwa [a.2.2] at h
        have hb_cell : X b.1 ∈ cellSquare k idx := by
          have h := mem_cellSquare_cellOf hk (hreg'.1 b.1); rwa [b.2.2] at h
        exact ⟨huv, dist_lt_of_mem_cellSquare hr0 hr1 ha_cell hb_cell, hz⟩
    simp_rw [hgraph_eq]
    have hsmall_idx : Real.exp 1 * (Fintype.card Vidx : ℝ) * p *
        Real.exp (-((Fintype.card Vidx : ℝ) * p) / 2) ≤ 1 / 2 := by
      have h1 : (Fintype.card Vidx : ℝ) * p ≤ (2 * ε₂ * (n : ℝ) * r ^ 2) * p :=
        mul_le_mul_of_nonneg_right hcnt_idx.2 hp0.le
      have h2 : Real.exp (-((Fintype.card Vidx : ℝ) * p) / 2) ≤ Real.exp (-a_exp) := by
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_right hcnt_idx.1 hp0.le
        rw [ha_eq]; linarith
      have hexp1_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      have hfront_nn : 0 ≤ Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) * p := by positivity
      calc
        Real.exp 1 * (Fintype.card Vidx : ℝ) * p *
            Real.exp (-((Fintype.card Vidx : ℝ) * p) / 2)
          ≤ Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) * p * Real.exp (-a_exp) := by
              have : Real.exp 1 * (Fintype.card Vidx : ℝ) * p ≤
                  Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) * p := by
                have := mul_le_mul_of_nonneg_left h1 hexp1_nn; linarith
              exact mul_le_mul this h2 (Real.exp_nonneg _) hfront_nn
        _ ≤ 1 / 2 := hsmall
    have her := measureReal_not_connected_le_exp hcard2_nat (hZ_indep.precomp hemb_inj)
      (fun e ↦ measurable_pi_apply (emb e)) hp0 (fun e ↦ hZp (emb e)) hsmall_idx
    have hexp_le : Real.exp (-((Fintype.card Vidx : ℝ) * p) / 2) ≤ Real.exp (-a_exp) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right hcnt_idx.1 hp0.le
      rw [ha_eq]; linarith
    refine her.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hcnt_idx.2 (by positivity)) hexp_le
      (Real.exp_nonneg _) (by positivity)
  have hcross_bound : ∀ j : Fin (k * k - 1),
      μZ.real {Z : EdgeIdx n → Bool |
        ¬ ∃ u v : {v : Fin n // v ∉ Vdel},
          cellOf k hk (X u.1) = ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩ ∧
          cellOf k hk (X v.1) = ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ ∧
          (vertexDeletedGraph r X Z Vdel).Adj u v} ≤
        Real.exp (-p * (ε₁ * (n : ℝ) * r ^ 2 / 200) ^ 2) := by
    intro j
    let idx₁ : Fin (k * k) := ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩
    let idx₂ : Fin (k * k) := ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩
    let V₁ := {v : Fin n // v ∉ Vdel ∧ cellOf k hk (X v) = idx₁}
    let V₂ := {v : Fin n // v ∉ Vdel ∧ cellOf k hk (X v) = idx₂}
    have hcard₁ : Fintype.card V₁ = cellCount Vdel k hk idx₁ X := by
      rw [cellCount_def, Fintype.card_subtype]; congr 2
    have hcard₂ : Fintype.card V₂ = cellCount Vdel k hk idx₂ X := by
      rw [cellCount_def, Fintype.card_subtype]; congr 2
    have hne_idx : idx₁ ≠ idx₂ := fun h ↦ by
      have := congrArg Fin.val h; dsimp [idx₁, idx₂] at this; omega
    let fedge : V₁ × V₂ → EdgeIdx n := fun ⟨u, v⟩ ↦
      ⟨s(u.1, v.1), Sym2.mk_isDiag_iff.not.mpr fun huv ↦
        hne_idx (u.2.2.symm.trans (congrArg (cellOf k hk ∘ X) huv |>.trans v.2.2))⟩
    have hfedge_inj : Function.Injective fedge := by
      rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hu, hv⟩ | ⟨huv, _⟩
      · exact Prod.ext (Subtype.ext hu) (Subtype.ext hv)
      · exact False.elim (hne_idx
          (u₁.2.2.symm.trans (congrArg (cellOf k hk ∘ X) huv |>.trans v₂.2.2)))
    have hsub_j : {Z : EdgeIdx n → Bool |
        ¬ ∃ u v : {v : Fin n // v ∉ Vdel},
          cellOf k hk (X u.1) = idx₁ ∧ cellOf k hk (X v.1) = idx₂ ∧
          (vertexDeletedGraph r X Z Vdel).Adj u v} ⊆
        ⋂ p_pair : V₁ × V₂, {Z : EdgeIdx n → Bool | Z (fedge p_pair) = false} := by
      intro Z hZ
      rw [Set.mem_iInter]
      rintro ⟨u, v⟩
      by_contra htrue
      have hZtrue : Z (fedge (u, v)) = true := by cases hval : Z (fedge (u, v)) <;> simp_all
      apply hZ
      refine ⟨⟨u.1, u.2.1⟩, ⟨v.1, v.2.1⟩, u.2.2, v.2.2, ?_⟩
      rw [vertexDeletedGraph_adj, brggGraph_adj]
      have huv : u.1 ≠ v.1 := fun h ↦
        hne_idx (u.2.2.symm.trans (congrArg (cellOf k hk ∘ X) h |>.trans v.2.2))
      have hu_cell : X u.1 ∈ cellSquare k idx₁ := by
        have h := mem_cellSquare_cellOf hk (hreg'.1 u.1); rwa [u.2.2] at h
      have hv_cell : X v.1 ∈ cellSquare k idx₂ := by
        have h := mem_cellSquare_cellOf hk (hreg'.1 v.1); rwa [v.2.2] at h
      exact ⟨huv, dist_lt_of_mem_adj_cellSquare hr0 hr1 hu_cell hv_cell, hZtrue⟩
    let S_edges : Finset (EdgeIdx n) := Finset.univ.image fedge
    have hS_card : S_edges.card = Fintype.card V₁ * Fintype.card V₂ := by
      rw [Finset.card_image_of_injective _ hfedge_inj, Finset.card_univ, Fintype.card_prod]
    have hinter_eq : (⋂ p_pair : V₁ × V₂, {Z : EdgeIdx n → Bool | Z (fedge p_pair) = false}) =
        (S_edges : Set (EdgeIdx n)).pi (fun _ ↦ ({false} : Set Bool)) := by
      ext Z
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, S_edges,
        Finset.mem_image, Finset.mem_univ, true_and, Set.mem_singleton_iff]
      constructor
      · rintro h e ⟨p_pair, rfl⟩; exact h p_pair
      · intro h p_pair; exact h (fedge p_pair) ⟨p_pair, rfl⟩
    have hmeas_pi : μZ.real ((S_edges : Set (EdgeIdx n)).pi (fun _ ↦ ({false} : Set Bool))) =
        (1 - p) ^ (Fintype.card V₁ * Fintype.card V₂) := by
      dsimp [μZ]
      rw [measureReal_def, Measure.pi_pi_finset]
      simp [← measureReal_def, bernoulliBoolMeasure_real_false hp0.le hp1, hS_card,
        ENNReal.toReal_pow]
    have h1mp : (1 - p) ^ (Fintype.card V₁ * Fintype.card V₂) ≤
        Real.exp (-p * (ε₁ * (n : ℝ) * r ^ 2 / 200) ^ 2) := by
      have h1 : (1 - p) ^ (Fintype.card V₁ * Fintype.card V₂) ≤
          (Real.exp (-p)) ^ (Fintype.card V₁ * Fintype.card V₂) :=
        pow_le_pow_left₀ (sub_nonneg.mpr hp1) (by linarith [Real.add_one_le_exp (-p)]) _
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hc1 : ε₁ * (n : ℝ) * r ^ 2 / 200 ≤ (Fintype.card V₁ : ℝ) := by
        rw [hcard₁]; exact (hcnt idx₁).1
      have hc2 : ε₁ * (n : ℝ) * r ^ 2 / 200 ≤ (Fintype.card V₂ : ℝ) := by
        rw [hcard₂]; exact (hcnt idx₂).1
      have hprod_ge : (ε₁ * (n : ℝ) * r ^ 2 / 200) ^ 2 ≤
          ((Fintype.card V₁ * Fintype.card V₂ : ℕ) : ℝ) := by
        rw [Nat.cast_mul, sq]
        exact mul_le_mul hc1 hc2 (by positivity) (Nat.cast_nonneg _)
      have h0 : p * (ε₁ * (n : ℝ) * r ^ 2 / 200) ^ 2 ≤
          p * ((Fintype.card V₁ * Fintype.card V₂ : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hprod_ge hp0.le
      linarith only [h0]
    exact (measureReal_mono hsub_j (measure_ne_top μZ _)).trans
      (hinter_eq ▸ (hmeas_pi ▸ h1mp))
  have hk_le : (k : ℝ) ≤ 5 / r := by
    have hinv := (inv_gridSideCount_bounds hr0 hr1).1
    have h1 : r * (k : ℝ) < 5 := by linarith [(div_lt_div_iff₀ (by norm_num) hk_pos).mp hinv]
    exact (le_div_iff₀ hr0).mpr (by linarith)
  have hnr2p1 : 1 ≤ (n : ℝ) * r ^ 2 * p := by
    nlinarith only [hM₀.trans hM, hlog1, hnrp]
  have hnr2_ge1 : 1 ≤ (n : ℝ) * r ^ 2 :=
    le_trans hnr2p1 (mul_le_of_le_one_right (by positivity) hp1)
  have hk2_le_25n : ((k * k : ℕ) : ℝ) ≤ 25 * (n : ℝ) := by
    push_cast
    have h1 : (k : ℝ) * r ≤ 5 := (le_div_iff₀ hr0).mp hk_le
    have hkr_nn : 0 ≤ (k : ℝ) * r := by positivity
    have hsq : (k : ℝ) * (k : ℝ) * r ^ 2 = ((k : ℝ) * r) ^ 2 := by ring
    have hk2_r2 : (k : ℝ) * (k : ℝ) * r ^ 2 ≤ 25 := by
      rw [hsq]; nlinarith only [h1, hkr_nn]
    nlinarith only [hk2_r2, hnr2_ge1]
  have hk2m1_le : ((k * k - 1 : ℕ) : ℝ) ≤ 25 * (n : ℝ) :=
    (by exact_mod_cast (Nat.sub_le (k * k) 1 : k * k - 1 ≤ k * k) :
      ((k * k - 1 : ℕ) : ℝ) ≤ ((k * k : ℕ) : ℝ)).trans hk2_le_25n
  have hsum_Z : μZ.real (eventTotFixedZ r hr0 hr1 Vdel X)ᶜ ≤
      ((k * k : ℕ) : ℝ) * (2 * Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) * Real.exp (-a_exp)) +
        ((k * k - 1 : ℕ) : ℝ) * Real.exp (-p * (ε₁ * (n : ℝ) * r ^ 2 / 200) ^ 2) := by
    calc
      μZ.real (eventTotFixedZ r hr0 hr1 Vdel X)ᶜ
        ≤ μZ.real _ := measureReal_mono hsub (measure_ne_top μZ _)
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ _ := add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)
      _ ≤ _ := add_le_add
            ((Finset.sum_le_sum fun idx _ ↦ hcell_bound idx).trans (by simp))
            ((Finset.sum_le_sum fun j _ ↦ hcross_bound j).trans (by simp))
  have hnrp_nn : 0 ≤ (n : ℝ) * r ^ 2 * p := by positivity
  have h1_term :
      Real.exp (-a_exp) ≤ Real.exp (-2 * C_tot * (n : ℝ) * r ^ 2 * p) := by
    refine Real.exp_le_exp.mpr ?_
    rw [ha_eq]
    have h2C : 2 * C_tot ≤ ε₁ / 400 := by linarith only [hC_tot_le1, hε₁]
    have hmul := mul_le_mul_of_nonneg_right h2C hnrp_nn
    linarith only [hmul]
  have h2_term : Real.exp (-p * (ε₁ * (n : ℝ) * r ^ 2 / 200) ^ 2) ≤
      Real.exp (-2 * C_tot * (n : ℝ) * r ^ 2 * p) := by
    refine Real.exp_le_exp.mpr ?_
    have hnr2_le : (n : ℝ) * r ^ 2 ≤ ((n : ℝ) * r ^ 2) ^ 2 := by nlinarith only [hnr2_ge1]
    have hsq_ge : 2 * C_tot * ((n : ℝ) * r ^ 2 * p) ≤
        p * (ε₁ * (n : ℝ) * r ^ 2 / 200) ^ 2 := by
      have h1 : 2 * C_tot ≤ (ε₁ / 200) ^ 2 := by linarith only [hC_tot_le2]
      calc
        2 * C_tot * ((n : ℝ) * r ^ 2 * p)
          ≤ (ε₁ / 200) ^ 2 * ((n : ℝ) * r ^ 2 * p) :=
              mul_le_mul_of_nonneg_right h1 hnrp_nn
        _ ≤ (ε₁ / 200) ^ 2 * (((n : ℝ) * r ^ 2) ^ 2 * p) := by
              gcongr
        _ = p * (ε₁ * (n : ℝ) * r ^ 2 / 200) ^ 2 := by ring
    linarith only [hsq_ge]
  have hpref_le : (25 * (n : ℝ) * (4 * Real.exp 1 * ε₂ * (n : ℝ)) + 25 * (n : ℝ)) *
      Real.exp (-C_tot * (n : ℝ) * r ^ 2 * p) ≤ 1 := by
    have hC4 : 4 ≤ C_tot * M := (div_le_iff₀ hC_tot).mp hM_C |>.trans_eq (mul_comm _ _)
    have hlog4 : 4 * Real.log (n : ℝ) ≤ C_tot * (n : ℝ) * r ^ 2 * p := by
      have h1 := mul_le_mul_of_nonneg_left hnrp hC_tot.le
      nlinarith only [hC4, h1, hlog1]
    have hexp_le : Real.exp (-C_tot * (n : ℝ) * r ^ 2 * p) ≤ ((n : ℝ) ^ 4)⁻¹ := by
      calc
        Real.exp (-C_tot * (n : ℝ) * r ^ 2 * p)
          ≤ Real.exp (-(4 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hlog4])
        _ = (Real.exp (4 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
        _ = ((n : ℝ) ^ 4)⁻¹ := by
            rw [show (4 : ℝ) * Real.log (n : ℝ) = ((4 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
              Real.exp_nat_mul, Real.exp_log hn_pos]
    have hpref_n4 : 25 * (n : ℝ) * (4 * Real.exp 1 * ε₂ * (n : ℝ)) + 25 * (n : ℝ) ≤
        (100 * Real.exp 1 * ε₂ + 25) * (n : ℝ) ^ 2 := by
      have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn50]
      calc
        25 * (n : ℝ) * (4 * Real.exp 1 * ε₂ * (n : ℝ)) + 25 * (n : ℝ)
          = 100 * Real.exp 1 * ε₂ * (n : ℝ) ^ 2 + 25 * (n : ℝ) := by ring
        _ ≤ 100 * Real.exp 1 * ε₂ * (n : ℝ) ^ 2 + 25 * (n : ℝ) ^ 2 := by gcongr
        _ = (100 * Real.exp 1 * ε₂ + 25) * (n : ℝ) ^ 2 := by ring
    have hexp_exp1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hcoef_le : 100 * Real.exp 1 * ε₂ + 25 ≤ (n : ℝ) ^ 2 := by
      have h1 : 100 * Real.exp 1 * ε₂ + 25 ≤ 100 * 3 * ε₂ + 25 := by
        nlinarith only [hexp_exp1, hε₂_pos]
      exact h1.trans (hn_big.trans (by nlinarith only [hn50]))
    calc
      (25 * (n : ℝ) * (4 * Real.exp 1 * ε₂ * (n : ℝ)) + 25 * (n : ℝ)) *
          Real.exp (-C_tot * (n : ℝ) * r ^ 2 * p)
        ≤ ((100 * Real.exp 1 * ε₂ + 25) * (n : ℝ) ^ 2) * ((n : ℝ) ^ 4)⁻¹ :=
            mul_le_mul hpref_n4 hexp_le (Real.exp_nonneg _) (by positivity)
      _ ≤ ((n : ℝ) ^ 2 * (n : ℝ) ^ 2) * ((n : ℝ) ^ 4)⁻¹ := by gcongr
      _ = (n : ℝ) ^ 4 * ((n : ℝ) ^ 4)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hr2_le1 : r ^ 2 ≤ 1 := (sq_le_one_iff₀ hr0.le).mpr hr1.le
  have hexp_split : Real.exp (-2 * C_tot * (n : ℝ) * r ^ 2 * p) =
      Real.exp (-C_tot * (n : ℝ) * r ^ 2 * p) * Real.exp (-C_tot * (n : ℝ) * r ^ 2 * p) := by
    rw [← Real.exp_add]; congr 1; ring
  have ht1_le : ((k * k : ℕ) : ℝ) *
        (2 * Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) * Real.exp (-a_exp)) ≤
      (25 * (n : ℝ) * (4 * Real.exp 1 * ε₂ * (n : ℝ))) *
        Real.exp (-2 * C_tot * (n : ℝ) * r ^ 2 * p) := by
    have hfront : 2 * Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2) ≤ 4 * Real.exp 1 * ε₂ * (n : ℝ) := by
      have hnr2 : (n : ℝ) * r ^ 2 ≤ (n : ℝ) := mul_le_of_le_one_right hn_pos.le hr2_le1
      calc
        2 * Real.exp 1 * (2 * ε₂ * (n : ℝ) * r ^ 2)
          = (4 * Real.exp 1 * ε₂) * ((n : ℝ) * r ^ 2) := by ring
        _ ≤ (4 * Real.exp 1 * ε₂) * (n : ℝ) := mul_le_mul_of_nonneg_left hnr2 (by positivity)
        _ = 4 * Real.exp 1 * ε₂ * (n : ℝ) := by ring
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul hk2_le_25n hfront (by positivity) (by positivity)) h1_term
      (Real.exp_nonneg _) (by positivity)
  have ht2_le : ((k * k - 1 : ℕ) : ℝ) * Real.exp (-p * (ε₁ * (n : ℝ) * r ^ 2 / 200) ^ 2) ≤
      (25 * (n : ℝ)) * Real.exp (-2 * C_tot * (n : ℝ) * r ^ 2 * p) :=
    mul_le_mul hk2m1_le h2_term (Real.exp_nonneg _) (by positivity)
  calc
    μZ.real (eventTotFixedZ r hr0 hr1 Vdel X)ᶜ
      ≤ (25 * (n : ℝ) * (4 * Real.exp 1 * ε₂ * (n : ℝ)) + 25 * (n : ℝ)) *
          Real.exp (-2 * C_tot * (n : ℝ) * r ^ 2 * p) := by
            linarith only [hsum_Z, ht1_le, ht2_le]
    _ = ((25 * (n : ℝ) * (4 * Real.exp 1 * ε₂ * (n : ℝ)) + 25 * (n : ℝ)) *
          Real.exp (-C_tot * (n : ℝ) * r ^ 2 * p)) * Real.exp (-C_tot * (n : ℝ) * r ^ 2 * p) := by
          rw [hexp_split]; ring
    _ ≤ 1 * Real.exp (-C_tot * (n : ℝ) * r ^ 2 * p) :=
          mul_le_mul_of_nonneg_right hpref_le (Real.exp_nonneg _)
    _ = Real.exp (-C_tot * (n : ℝ) * r ^ 2 * p) := one_mul _

/-- Fixed-location vertex-degree concentration event on `BRGGFixedSample n`: every vertex has
degree between `ε₁ * n * r² * p / 400` and `363 * ε₂ * n * r² * p`. -/
def eventNeiFixed {n : ℕ} (r p ε₁ ε₂ : ℝ) (X : Fin n → Point2) : Set (BRGGFixedSample n) :=
  {zw | ∀ u : Fin n,
    ε₁ * (n : ℝ) * r ^ 2 * p / 400 ≤ (vertexDegree r X zw.1 u : ℝ) ∧
      (vertexDegree r X zw.1 u : ℝ) ≤ 363 * ε₂ * (n : ℝ) * r ^ 2 * p}

/-- Edge-state coordinate projection of `eventNeiFixed`. -/
def eventNeiFixedZ {n : ℕ} (r p ε₁ ε₂ : ℝ) (X : Fin n → Point2) : Set (EdgeIdx n → Bool) :=
  {Z | ∀ u : Fin n,
    ε₁ * (n : ℝ) * r ^ 2 * p / 400 ≤ (vertexDegree r X Z u : ℝ) ∧
      (vertexDegree r X Z u : ℝ) ≤ 363 * ε₂ * (n : ℝ) * r ^ 2 * p}

/-- Unfolding lemma for `eventNeiFixed`. -/
theorem eventNeiFixed_def {n : ℕ} (r p ε₁ ε₂ : ℝ) (X : Fin n → Point2) :
    eventNeiFixed r p ε₁ ε₂ X =
      {zw | ∀ u : Fin n,
        ε₁ * (n : ℝ) * r ^ 2 * p / 400 ≤ (vertexDegree r X zw.1 u : ℝ) ∧
          (vertexDegree r X zw.1 u : ℝ) ≤ 363 * ε₂ * (n : ℝ) * r ^ 2 * p} :=
  (rfl)

/-- Unfolding lemma for `eventNeiFixedZ`. -/
theorem eventNeiFixedZ_def {n : ℕ} (r p ε₁ ε₂ : ℝ) (X : Fin n → Point2) :
    eventNeiFixedZ r p ε₁ ε₂ X =
      {Z | ∀ u : Fin n,
        ε₁ * (n : ℝ) * r ^ 2 * p / 400 ≤ (vertexDegree r X Z u : ℝ) ∧
          (vertexDegree r X Z u : ℝ) ≤ 363 * ε₂ * (n : ℝ) * r ^ 2 * p} :=
  (rfl)

/-- Membership characterization for `eventNeiFixed`. -/
theorem mem_eventNeiFixed {n : ℕ} {r p ε₁ ε₂ : ℝ} {X : Fin n → Point2}
    {zw : BRGGFixedSample n} :
    zw ∈ eventNeiFixed r p ε₁ ε₂ X ↔
      ∀ u : Fin n,
        ε₁ * (n : ℝ) * r ^ 2 * p / 400 ≤ (vertexDegree r X zw.1 u : ℝ) ∧
          (vertexDegree r X zw.1 u : ℝ) ≤ 363 * ε₂ * (n : ℝ) * r ^ 2 * p :=
  Iff.rfl

/-- Membership characterization for `eventNeiFixedZ`. -/
theorem mem_eventNeiFixedZ {n : ℕ} {r p ε₁ ε₂ : ℝ} {X : Fin n → Point2}
    {Z : EdgeIdx n → Bool} :
    Z ∈ eventNeiFixedZ r p ε₁ ε₂ X ↔
      ∀ u : Fin n,
        ε₁ * (n : ℝ) * r ^ 2 * p / 400 ≤ (vertexDegree r X Z u : ℝ) ∧
          (vertexDegree r X Z u : ℝ) ≤ 363 * ε₂ * (n : ℝ) * r ^ 2 * p :=
  Iff.rfl

/-- Measurability of `eventNeiFixedZ r p ε₁ ε₂ X`. -/
theorem measurableSet_eventNeiFixedZ (n : ℕ) (r p ε₁ ε₂ : ℝ) (X : Fin n → Point2) :
    MeasurableSet (eventNeiFixedZ (n := n) r p ε₁ ε₂ X) := by
  let T : Set (SimpleGraph (Fin n)) :=
    {G | ∀ u : Fin n,
      let _ := Classical.decRel G.Adj
      ε₁ * (n : ℝ) * r ^ 2 * p / 400 ≤ ((G.neighborFinset u).card : ℝ) ∧
        ((G.neighborFinset u).card : ℝ) ≤ 363 * ε₂ * (n : ℝ) * r ^ 2 * p}
  have heq : eventNeiFixedZ (n := n) r p ε₁ ε₂ X = (fun Z ↦ brggGraph r X Z) ⁻¹' T := by
    ext Z
    simp only [eventNeiFixedZ, Set.mem_ofPred_eq, Set.mem_preimage, T, vertexDegree_def]
  rw [heq]
  exact ((measurable_brggGraph n r).comp (measurable_const.prodMk measurable_id))
    (t := T) trivial

/-- Measurability of `eventNeiFixed r p ε₁ ε₂ X`. -/
theorem measurableSet_eventNeiFixed (n : ℕ) (r p ε₁ ε₂ : ℝ) (X : Fin n → Point2) :
    MeasurableSet (eventNeiFixed (n := n) r p ε₁ ε₂ X) := by
  have heq : eventNeiFixed (n := n) r p ε₁ ε₂ X =
      (fun zw : BRGGFixedSample n ↦ zw.1) ⁻¹' eventNeiFixedZ r p ε₁ ε₂ X :=
    rfl
  rw [heq]
  exact measurable_fst (measurableSet_eventNeiFixedZ n r p ε₁ ε₂ X)

/-- On `eventNeiFixedZ`, `edgeCount r X Z ≤ 182 * ε₂ * n^2 * r^2 * p`. -/
theorem edgeCount_le_of_mem_eventNeiFixedZ {n : ℕ} {r p ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    {X : Fin n → Point2} {Z : EdgeIdx n → Bool}
    (hZ : Z ∈ eventNeiFixedZ r p ε₁ ε₂ X) (hnrp : 0 ≤ (n : ℝ) ^ 2 * r ^ 2 * p) :
    (edgeCount r X Z : ℝ) ≤ 182 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p := by
  have hsum_nat := sum_vertexDegree_eq_twice_edgeCount r X Z
  have hsum_real : ∑ u : Fin n, (vertexDegree r X Z u : ℝ) = 2 * (edgeCount r X Z : ℝ) := by
    exact_mod_cast hsum_nat
  have hle : ∑ u : Fin n, (vertexDegree r X Z u : ℝ) ≤
      363 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p := by
    calc
      ∑ u : Fin n, (vertexDegree r X Z u : ℝ)
        ≤ ∑ _u : Fin n, 363 * ε₂ * (n : ℝ) * r ^ 2 * p :=
          Finset.sum_le_sum fun u _ ↦ (hZ u).2
      _ = 363 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hhalf : (363 / 2 : ℝ) * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p ≤
      182 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p := by
    nlinarith only [hε₂, hnrp]
  linarith

/-- On `eventNeiFixed`, `edgeCount r X zw.1 ≤ 182 * ε₂ * n^2 * r^2 * p`. -/
theorem edgeCount_le_of_mem_eventNeiFixed {n : ℕ} {r p ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    {X : Fin n → Point2} {zw : BRGGFixedSample n}
    (hzw : zw ∈ eventNeiFixed r p ε₁ ε₂ X) (hnrp : 0 ≤ (n : ℝ) ^ 2 * r ^ 2 * p) :
    (edgeCount r X zw.1 : ℝ) ≤ 182 * ε₂ * (n : ℝ) ^ 2 * r ^ 2 * p :=
  edgeCount_le_of_mem_eventNeiFixedZ hε₂ hzw hnrp

/-- Exponential tail bound for `(eventNeiFixed r p ε₁ ε₂ X)ᶜ` when `X` satisfies
`IsRegularVertexConfig`. -/
theorem exists_const_measureReal_compl_eventNeiFixed_le {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : ε₁ ≤ ε₂) :
    ∃ C_nei > 0, ∃ M₀ ≥ (1 : ℝ), ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      ∀ {r p : ℝ} (hr0 : 0 < r) (hr1 : r < 1), 0 < p → p ≤ 1 →
      ∀ {M : ℝ}, M₀ ≤ M → M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 * p →
      ∀ {X : Fin n → Point2}, IsRegularVertexConfig r ε₁ ε₂ hr0 hr1 X →
      ∀ {μW : Measure ℝ} [IsProbabilityMeasure μW],
      (brggFixedMeasure n p μW).real (eventNeiFixed r p ε₁ ε₂ X)ᶜ ≤
        Real.exp (-C_nei * (n : ℝ) * r ^ 2 * p) := by
  classical
  have hε₂_pos : 0 < ε₂ := hε₁.trans_le hε₂
  obtain ⟨C_nei, hC_nei_eq⟩ : ∃ C_nei : ℝ, C_nei = ε₁ / 6400 := ⟨_, rfl⟩
  have hC_nei : 0 < C_nei := by rw [hC_nei_eq]; positivity
  obtain ⟨M₀, hM₀_eq⟩ : ∃ M₀ : ℝ, M₀ = max 1 (12800 / ε₁) := ⟨_, rfl⟩
  have hM₀ : 1 ≤ M₀ := by rw [hM₀_eq]; exact le_max_left _ _
  refine ⟨C_nei, hC_nei, M₀, hM₀, 4, ?_⟩
  intro n hn r p hr0 hr1 hp0 hp1 M hM hnrp X hreg μW _
  have hpre : (eventNeiFixed r p ε₁ ε₂ X)ᶜ =
      {zw : BRGGFixedSample n | zw.1 ∈ (eventNeiFixedZ r p ε₁ ε₂ X)ᶜ} := rfl
  rw [hpre, brggFixedMeasure_real_preimage_z, brggZMeasure_def]
  let μZ : Measure (EdgeIdx n → Bool) := Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p
  have hμZ_prob : IsProbabilityMeasure μZ := by dsimp [μZ]; infer_instance
  have hn_cast : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_cast]
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    exact Real.exp_one_lt_d9.le.trans (by linarith only [hn_cast])
  have hM_12800 : 12800 / ε₁ ≤ M := by
    rw [hM₀_eq] at hM; exact (le_max_right _ _).trans hM
  have hM_800 : 800 / ε₁ ≤ M := (div_le_div_of_nonneg_right (by norm_num) hε₁.le).trans hM_12800
  have hcard4 : 4 ≤ ε₁ * (n : ℝ) * r ^ 2 / 100 := by
    have h1 : 800 ≤ ε₁ * M := (div_le_iff₀ hε₁).mp hM_800 |>.trans_eq (mul_comm _ _)
    have h2 : M * Real.log (n : ℝ) ≤ (n : ℝ) * r ^ 2 :=
      hnrp.trans (mul_le_of_le_one_right (by positivity) hp1)
    have h3 : 800 ≤ ε₁ * ((n : ℝ) * r ^ 2) := by
      have h4 := mul_le_mul_of_nonneg_left h2 hε₁.le
      nlinarith only [h1, h4, hlog1, hε₁]
    linarith only [h3]
  have hZ_indep : iIndepFun (fun e (Z : EdgeIdx n → Bool) ↦ Z e) μZ :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hsub : (eventNeiFixedZ r p ε₁ ε₂ X)ᶜ ⊆
      ⋃ u : Fin n, {Z : EdgeIdx n → Bool |
        ¬ (ε₁ * (n : ℝ) * r ^ 2 * p / 400 ≤ (vertexDegree r X Z u : ℝ) ∧
          (vertexDegree r X Z u : ℝ) ≤ 363 * ε₂ * (n : ℝ) * r ^ 2 * p)} := by
    intro Z hZ
    rw [Set.mem_compl_iff, mem_eventNeiFixedZ, not_forall] at hZ
    exact Set.mem_iUnion.mpr hZ
  have hu_bound : ∀ u : Fin n,
      μZ.real {Z : EdgeIdx n → Bool |
        ¬ (ε₁ * (n : ℝ) * r ^ 2 * p / 400 ≤ (vertexDegree r X Z u : ℝ) ∧
          (vertexDegree r X Z u : ℝ) ≤ 363 * ε₂ * (n : ℝ) * r ^ 2 * p)} ≤
        2 * Real.exp (-2 * C_nei * (n : ℝ) * r ^ 2 * p) := by
    intro u
    let Ngeom := geomNeighbors r X u
    let ι := {v : Fin n // v ∈ Ngeom}
    let emb : ι → EdgeIdx n := fun v ↦
      ⟨s(u, v.1), Sym2.mk_isDiag_iff.not.mpr (mem_geomNeighbors.mp v.2).1⟩
    have hemb_inj : Function.Injective emb := fun v₁ v₂ h ↦ by
      have hs : s(u, v₁.1) = s(u, v₂.1) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hs with ⟨_, hv⟩ | ⟨hu, _⟩
      · exact Subtype.ext hv
      · exact False.elim ((mem_geomNeighbors.mp v₂.2).1 hu)
    let S : ι → (EdgeIdx n → Bool) → ℝ := fun v Z ↦
      ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ)) (Z (emb v))
    have hS_meas : ∀ v : ι, Measurable (S v) := fun v ↦
      (measurable_const.indicator (measurableSet_singleton true)).comp
        (measurable_pi_apply (emb v))
    have hS_indep : iIndepFun S μZ :=
      (hZ_indep.precomp hemb_inj).comp
        (fun _ ↦ ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ)))
        fun _ ↦ measurable_const.indicator (measurableSet_singleton true)
    have h01 : ∀ v : ι, ∀ᵐ Z ∂μZ, S v Z ∈ Set.Icc (0 : ℝ) 1 := fun v ↦
      ae_of_all _ fun Z ↦ by
        dsimp [S]
        by_cases hZ : Z (emb v) = true <;> simp [hZ]
    have hmean_v : ∀ v : ι, ∫ Z, S v Z ∂μZ = p := fun v ↦ by
      have hm : Measurable (fun b : Bool ↦ ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ)) b) :=
        measurable_const.indicator (measurableSet_singleton true)
      have mp := MeasureTheory.measurePreserving_eval
        (fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p) (emb v)
      change ∫ Z, (fun b : Bool ↦ ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ)) b)
        (Z (emb v)) ∂(Measure.pi fun _ : EdgeIdx n ↦ bernoulliBoolMeasure p) = p
      rw [← integral_map mp.measurable.aemeasurable hm.aestronglyMeasurable, mp.map_eq,
        integral_indicator_const (1 : ℝ) (measurableSet_singleton true), smul_eq_mul, mul_one,
        bernoulliBoolMeasure_real_true hp0.le hp1]
    have hdeg_eq : ∀ Z : EdgeIdx n → Bool, (vertexDegree r X Z u : ℝ) = ∑ v : ι, S v Z := fun Z ↦ by
      rw [vertexDegree_eq_card_filter]
      have hcard_bij : (Finset.univ.filter fun v : Fin n ↦
          ∃ huv : u ≠ v, dist (X u) (X v) < r ∧
            Z ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ = true).card =
          (Finset.univ.filter fun v : ι ↦ Z (emb v) = true).card := by
        symm
        refine Finset.card_bij (fun v _ ↦ v.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · intro v hv
          rw [Finset.mem_filter] at hv ⊢
          have hv_mem := mem_geomNeighbors.mp v.2
          exact ⟨Finset.mem_univ _, hv_mem.1, hv_mem.2, hv.2⟩
        · intro v hv
          rw [Finset.mem_filter] at hv
          rcases hv.2 with ⟨huv, hdist, hZ⟩
          have hvN : v ∈ Ngeom := mem_geomNeighbors.mpr ⟨huv, hdist⟩
          exact ⟨⟨v, hvN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ⟩, rfl⟩
      rw [hcard_bij, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp [S]
      by_cases hZ : Z (emb v) = true <;> simp [hZ]
    have hcard_ι : (Fintype.card ι : ℝ) = (Ngeom.card : ℝ) := by
      rw [Fintype.card_coe]
    set θ : ℝ := ∑ v : ι, ∫ Z, S v Z ∂μZ
    have hθ_eq : θ = (Ngeom.card : ℝ) * p := by
      simp [θ, hmean_v, hcard_ι]
    have hNgeom := geomNeighbors_card_bounds hreg hcard4 u
    have hθ_lo : ε₁ * (n : ℝ) * r ^ 2 * p / 200 ≤ θ := by
      rw [hθ_eq]
      have := mul_le_mul_of_nonneg_right hNgeom.1 hp0.le
      linarith only [this]
    have hθ_hi : θ ≤ 242 * ε₂ * (n : ℝ) * r ^ 2 * p := by
      rw [hθ_eq]
      have := mul_le_mul_of_nonneg_right hNgeom.2 hp0.le
      linarith only [this]
    have hsub_u : {Z : EdgeIdx n → Bool |
        ¬ (ε₁ * (n : ℝ) * r ^ 2 * p / 400 ≤ (vertexDegree r X Z u : ℝ) ∧
          (vertexDegree r X Z u : ℝ) ≤ 363 * ε₂ * (n : ℝ) * r ^ 2 * p)} ⊆
        {Z | θ * (1 / 2 : ℝ) ≤ |∑ v : ι, S v Z - θ|} := by
      intro Z hbad
      simp only [Set.mem_ofPred_eq] at hbad ⊢
      rw [hdeg_eq Z] at hbad
      rw [le_abs]
      by_cases hlow : ∑ v : ι, S v Z < ε₁ * (n : ℝ) * r ^ 2 * p / 400
      · right; linarith only [hlow, hθ_lo]
      · push Not at hlow
        have hhi : 363 * ε₂ * (n : ℝ) * r ^ 2 * p < ∑ v : ι, S v Z := by
          by_contra hle; push Not at hle; exact hbad ⟨hlow, hle⟩
        left; linarith only [hhi, hθ_hi]
    have hconc := measureReal_abs_sum_sub_ge_le hS_indep hS_meas h01
      (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    have hexp_mono : 2 * Real.exp (-((1 / 2 : ℝ) ^ 2 / 4) * θ) ≤
        2 * Real.exp (-2 * C_nei * (n : ℝ) * r ^ 2 * p) := by
      have harg : -((1 / 2 : ℝ) ^ 2 / 4) * θ ≤ -2 * C_nei * (n : ℝ) * r ^ 2 * p := by
        rw [hC_nei_eq]
        linarith only [hθ_lo]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by norm_num)
    exact (measureReal_mono hsub_u (measure_ne_top μZ _)).trans (hconc.trans hexp_mono)
  have h2n_exp : 2 * (n : ℝ) * Real.exp (-C_nei * (n : ℝ) * r ^ 2 * p) ≤ 1 := by
    have h2n_le : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_cast]
    have hC2 : 2 ≤ C_nei * M := by
      have h1 : 12800 ≤ ε₁ * M := (div_le_iff₀ hε₁).mp hM_12800 |>.trans_eq (mul_comm _ _)
      rw [hC_nei_eq]
      linarith only [h1]
    have hlog2 : 2 * Real.log (n : ℝ) ≤ C_nei * (n : ℝ) * r ^ 2 * p := by
      have h1 := mul_le_mul_of_nonneg_left hnrp hC_nei.le
      nlinarith only [hC2, h1, hlog1]
    have hexp_le : Real.exp (-C_nei * (n : ℝ) * r ^ 2 * p) ≤ ((n : ℝ) ^ 2)⁻¹ := by
      calc
        Real.exp (-C_nei * (n : ℝ) * r ^ 2 * p)
          ≤ Real.exp (-(2 * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hlog2])
        _ = (Real.exp (2 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
        _ = ((n : ℝ) ^ 2)⁻¹ := by
            rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
              Real.exp_nat_mul, Real.exp_log hn_pos]
    calc
      2 * (n : ℝ) * Real.exp (-C_nei * (n : ℝ) * r ^ 2 * p)
        ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ :=
            mul_le_mul h2n_le hexp_le (Real.exp_nonneg _) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hexp_split : Real.exp (-2 * C_nei * (n : ℝ) * r ^ 2 * p) =
      Real.exp (-C_nei * (n : ℝ) * r ^ 2 * p) * Real.exp (-C_nei * (n : ℝ) * r ^ 2 * p) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    μZ.real (eventNeiFixedZ r p ε₁ ε₂ X)ᶜ
      ≤ μZ.real (⋃ u : Fin n, {Z : EdgeIdx n → Bool |
          ¬ (ε₁ * (n : ℝ) * r ^ 2 * p / 400 ≤ (vertexDegree r X Z u : ℝ) ∧
            (vertexDegree r X Z u : ℝ) ≤ 363 * ε₂ * (n : ℝ) * r ^ 2 * p)}) :=
          measureReal_mono hsub (measure_ne_top μZ _)
    _ ≤ ∑ u : Fin n, μZ.real {Z : EdgeIdx n → Bool |
          ¬ (ε₁ * (n : ℝ) * r ^ 2 * p / 400 ≤ (vertexDegree r X Z u : ℝ) ∧
            (vertexDegree r X Z u : ℝ) ≤ 363 * ε₂ * (n : ℝ) * r ^ 2 * p)} :=
          measureReal_iUnion_fintype_le _
    _ ≤ ∑ _u : Fin n, 2 * Real.exp (-2 * C_nei * (n : ℝ) * r ^ 2 * p) :=
          Finset.sum_le_sum fun u _ ↦ hu_bound u
    _ = 2 * (n : ℝ) * Real.exp (-2 * C_nei * (n : ℝ) * r ^ 2 * p) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    _ = (2 * (n : ℝ) * Real.exp (-C_nei * (n : ℝ) * r ^ 2 * p)) *
          Real.exp (-C_nei * (n : ℝ) * r ^ 2 * p) := by
          rw [hexp_split]; ring
    _ ≤ 1 * Real.exp (-C_nei * (n : ℝ) * r ^ 2 * p) :=
          mul_le_mul_of_nonneg_right h2n_exp (Real.exp_nonneg _)
    _ = Real.exp (-C_nei * (n : ℝ) * r ^ 2 * p) := one_mul _

end FixedConcentration

end Papers.arxiv_2608_08529

end
