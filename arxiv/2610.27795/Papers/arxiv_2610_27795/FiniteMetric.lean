module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeaki Yokota, "Metrization of the Fell
   Topology and the Wijsman Topology for the Box Metric on Closed Downward Families",
   arXiv:2610.27795v1, https://arxiv.org/abs/2610.27795. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27795.Defs

/-!
# Section 2: Finite Realization, Attainment, and `dFin` Metric Topology (`arXiv:2610.27795v1`)

This module formalizes Section 2 (`sec:finite-metric`) and the metric-topology part of the
introduction (`thm:intro-metric`) of Yokota (`arXiv:2610.27795v1`) on `DownwardFamily`, `Pyramid`,
and `MMClass` under standard Lean axioms:

- `exists_finite_realization_maps`, `thm_finite_realization`: constructive coordinate realization
  below a finite mm-space `T` inside the compact cube class `cubeClassOf T`.
- `prop_finite_coordinate`: equality of `X.orientedBoxDist T` and `boxInfDist T (associated X)`.
- `thm_compact_attainment`, `isLeast_cubeClassOf_boxInfDist`: attainment of `boxInfDist T A` in
  the compact intersection `A ∩ cubeClassOf T` for every `A : DownwardFamily` and finite `T`.
- `thm_coordinates_weak`, `isWeakLimit_iff_tendsto_finite_coords`,
  `tendsto_weakTop_iff_tendsto_finite_coords`: characterization of weak convergence of pyramids
  by pointwise convergence of all Box-distance coordinates or all finite-space coordinates.
- `metric_tail`, `sSup_metric_tail_le`: uniform `1 / k` tail bound on normalized coordinate
  differences outside `MMClass.finiteBounded k k`.
- `dFinTop_eq_finiteCoordTop`, `pyramidDFinMetricSpace_top_eq_weakTop`, `prop_metric_topology`,
  `thm_intro_metric`: identification of `dFinTop` with `finiteCoordTop` on `DownwardFamily` and
  with `Pyramid.weakTop` on `Pyramid`.
- `exists_nondegenerate_dFin_pos`: non-vacuity witness showing `dFin` separates distinct families.

## Source correspondence

- Compiled source: `pyramid-hyperspace-topology_en.tex` (`arXiv:2610.27795v1`):
  - `\label{thm:finite-realization}`: `exists_finite_realization_maps`, `thm_finite_realization`.
  - `\label{prop:finite-coordinate}`, `\eqref{eq:associated-coordinate}`:
    `prop_finite_coordinate`.
  - `\label{thm:compact-attainment}`, `\eqref{eq:compact-attainment}`:
    `thm_compact_attainment`, `isLeast_cubeClassOf_boxInfDist`.
  - `\label{thm:coordinates-weak}`: `thm_coordinates_weak`,
    `isWeakLimit_iff_tendsto_finite_coords`, `tendsto_weakTop_iff_tendsto_finite_coords`.
  - `\eqref{eq:metric-tail}`: `metric_tail`, `sSup_metric_tail_le`.
  - `\label{prop:metric-topology}`: `dFinTop_eq_finiteCoordTop`,
    `pyramidDFinMetricSpace_top_eq_weakTop`, `prop_metric_topology`.
  - `\label{thm:intro-metric}`: `thm_intro_metric`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_27795

open Filter Metric MeasureTheory MetricMeasure Set Topology
open scoped ENNReal NNReal Topology

/-! ### Finite Realization and Coordinate Representation -/

/-- Constructive coordinate realization for a finite target space: given
`orientedBoxEDist X T < ε` with `0 < ε < 1`, there exist a coupling `π` of `X` and `T`, a closed
set `S ⊆ X × T` of `π`-mass strictly greater than `1 - ε`, and `1`-Lipschitz coordinates
`u : Fin (#T) → X → [0, D]` controlling `dist t t'` by `sup_i |u_i(x) - u_i(x')| + ε` on `S`. -/
theorem exists_finite_realization_maps {X T : FullProbMMSpace} (hT : Finite T.carrier)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hbox : orientedBoxEDist X T < ENNReal.ofReal ε) :
    ∃ (π : TauCeti.Coupling X.probMeasure T.probMeasure)
      (S : Set (X.carrier × T.carrier))
      (u : Fin (Nat.card T.carrier) → X.carrier → ℝ),
      IsClosed S ∧
      1 - ENNReal.ofReal ε < (π : Measure (X.carrier × T.carrier)) S ∧
      (∀ i, LipschitzWith 1 (u i)) ∧
      (∀ i x, u i x ∈ Set.Icc (0 : ℝ) (FullProbMMSpace.diam T)) ∧
      (∀ p ∈ S, ∀ q ∈ S, dist p.2 q.2 ≤ (⨆ i, |u i p.1 - u i q.1|) + ε) := by
  rw [orientedBoxEDist_def] at hbox
  obtain ⟨π, S, hS_cl, hS_lt⟩ := by simpa only [iInf_lt_iff, exists_prop] using hbox
  have hcompl_lt : 1 - (π : Measure (X.carrier × T.carrier)) S < ENNReal.ofReal ε :=
    (le_max_right _ _).trans_lt hS_lt
  have hmass : 1 - ENNReal.ofReal ε < (π : Measure (X.carrier × T.carrier)) S := by
    refine lt_of_not_ge fun hle ↦ hcompl_lt.not_ge ?_
    exact ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) (by
      calc ENNReal.ofReal ε + (π : Measure (X.carrier × T.carrier)) S
          ≤ ENNReal.ofReal ε + (1 - ENNReal.ofReal ε) := by gcongr
        _ = 1 := add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr hε1.le))
  have hS_ne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
    ((ENNReal.ofReal_lt_one.mpr hε1).trans (by simpa [h] using hcompl_lt)).false
  have : Nonempty S := hS_ne.to_subtype
  have : Finite T.carrier := hT
  let m : ℕ := Nat.card T.carrier
  have : Nonempty (Fin m) := ⟨⟨0, Nat.card_pos⟩⟩
  let φ : Fin m ≃ T.carrier := (Finite.equivFinOfCardEq rfl).symm
  let D : ℝ := FullProbMMSpace.diam T
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  let u : Fin m → X.carrier → ℝ := fun i x ↦
    min D (⨅ p : S, dist x p.1.1 + dist p.1.2 (φ i))
  have hu_bdd (i : Fin m) (x : X.carrier) :
      BddBelow (Set.range fun p : S ↦ dist x p.1.1 + dist p.1.2 (φ i)) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; positivity⟩
  have hu_mem (i : Fin m) (x : X.carrier) : u i x ∈ Set.Icc (0 : ℝ) D :=
    ⟨le_min hD0 (le_ciInf fun _ ↦ by positivity), min_le_left _ _⟩
  have hu_lip (i : Fin m) : LipschitzWith 1 (u i) := LipschitzWith.mk_one fun x y ↦ by
    have hle (a b : X.carrier) : u i a ≤ u i b + dist a b :=
      (min_le_min (le_add_of_nonneg_right dist_nonneg) (sub_le_iff_le_add.mp (le_ciInf fun p ↦
        sub_le_iff_le_add.mpr (ciInf_le_of_le (hu_bdd i a) p
          (by linarith [dist_triangle a b p.1.1]))))).trans_eq (min_add_add_right D _ (dist a b))
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨by linarith [hle x y], by rw [dist_comm x y]; linarith [hle y x]⟩
  have hS_dist : ∀ p₁ ∈ S, ∀ p₂ ∈ S, dist p₁.2 p₂.2 - dist p₁.1 p₂.1 ≤ ε := fun p₁ hp₁ p₂ hp₂ ↦
    ((ENNReal.ofReal_lt_ofReal_iff hε0).mp ((le_iSup₂ (f := fun (q₁ : S) (q₂ : S) ↦
      ENNReal.ofReal (dist q₁.1.2 q₂.1.2 - dist q₁.1.1 q₂.1.1)) ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩).trans_lt
      ((le_max_left _ _).trans_lt hS_lt))).le
  have hu_upper {x t} (hxt : (x, t) ∈ S) (i : Fin m) : u i x ≤ dist t (φ i) :=
    (min_le_right _ _).trans ((ciInf_le (hu_bdd i _) ⟨(_, _), hxt⟩).trans_eq (by simp))
  have hu_lower {x t} (hxt : (x, t) ∈ S) (i : Fin m) : dist t (φ i) ≤ u i x + ε := by
    have hinf : dist t (φ i) ≤ (⨅ q : S, dist x q.1.1 + dist q.1.2 (φ i)) + ε :=
      sub_le_iff_le_add.mp (le_ciInf fun q ↦ by
        have := dist_triangle t q.1.2 (φ i)
        have := hS_dist (x, t) hxt q.1 q.2
        linarith)
    exact (le_min ((MMClass.dist_le_diam_of_isFinite hT t (φ i)).trans
      (le_add_of_nonneg_right hε0.le)) hinf).trans_eq (min_add_add_right D _ ε)
  refine ⟨π, S, u, hS_cl, hmass, hu_lip, hu_mem, fun p hp q hq ↦ ?_⟩
  let j : Fin m := φ.symm q.2
  have hj : φ j = q.2 := φ.apply_symm_apply q.2
  have h0 : u j q.1 = 0 :=
    le_antisymm ((hu_upper hq j).trans_eq (by simp [hj])) (hu_mem j q.1).1
  have hlow : dist p.2 q.2 ≤ |u j p.1 - u j q.1| + ε := by
    have hlow' := (hu_lower hp j).trans_eq' (congrArg (dist p.2) hj)
    rw [h0, sub_zero, abs_of_nonneg (hu_mem j p.1).1]
    exact hlow'
  have hsup : |u j p.1 - u j q.1| ≤ ⨆ i, |u i p.1 - u i q.1| :=
    le_ciSup (Finite.bddAbove_range (fun i ↦ |u i p.1 - u i q.1|)) j
  linarith

/-- Finite cube realization theorem: if a finite mm-space `T` lies within oriented Box distance
`< ε < 1` of `X`, then there exists `Z ∈ cubeClassOf T` satisfying `Z ≤ X` and `dist T Z ≤ ε`. -/
theorem thm_finite_realization {T X : MMClass} (hT : T.IsFinite) {ε : ℝ}
    (hε1 : ε < 1) (hbox : X.orientedBoxDist T < ε) :
    ∃ Z ∈ cubeClassOf T, Z ≤ X ∧ dist T Z ≤ ε := by
  rw [cubeClassOf_def]
  exact MMClass.exists_mem_cubeClass_le_of_orientedBoxDist_lt hT hbox hε1

/-- For every `X : MMClass` and finite `T : MMClass`, the oriented Box distance
`X.orientedBoxDist T` coincides with `boxInfDist T (Pyramid.associated X)`. -/
theorem prop_finite_coordinate (X : MMClass) {T : MMClass} (hT : T.IsFinite) :
    X.orientedBoxDist T = boxInfDist T (Pyramid.associated X : Set MMClass) := by
  rw [Pyramid.coe_associated]
  exact MMClass.orientedBoxDist_eq_boxInfDist_associated hT

/-! ### Compact Attainment for Downward Families -/

/-- Attainment of `boxInfDist T A`: for every `A : DownwardFamily` and finite `T : MMClass`, the
distance `boxInfDist T A` is attained by an element `Z ∈ A ∩ cubeClassOf T`, which minimizes
`dist T W` over `W ∈ A ∩ cubeClassOf T`. -/
theorem thm_compact_attainment (A : DownwardFamily) {T : MMClass} (hT : T.IsFinite) :
    ∃ Z ∈ (A : Set MMClass) ∩ cubeClassOf T,
      dist T Z = boxInfDist T (A : Set MMClass) ∧
        ∀ W ∈ (A : Set MMClass) ∩ cubeClassOf T, dist T Z ≤ dist T W := by
  rw [cubeClassOf_def]
  obtain ⟨Z, hZ, hdist⟩ := A.exists_mem_inter_cubeClass_eq_boxInfDist hT
  refine ⟨Z, hZ, hdist, fun W hW ↦ ?_⟩
  rw [hdist]
  exact boxInfDist_le_dist_of_mem hW.1

/-- Reformulation of compact attainment as `IsLeast` on the image of `dist T` over
`A ∩ cubeClassOf T`. -/
theorem isLeast_cubeClassOf_boxInfDist (A : DownwardFamily) {T : MMClass} (hT : T.IsFinite) :
    IsLeast ((fun Z ↦ dist T Z) '' ((A : Set MMClass) ∩ cubeClassOf T))
      (boxInfDist T (A : Set MMClass)) := by
  obtain ⟨Z, hZ, hdist, hmin⟩ := thm_compact_attainment A hT
  refine ⟨⟨Z, hZ, hdist⟩, ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  exact hdist ▸ hmin W hW

/-! ### Finite-Coordinate Characterization of Weak Convergence -/

/-- Uniform triangle-inequality comparison for coordinate differences of point-to-set Box
distances. -/
theorem abs_boxInfDist_sub_le_two_mul_dist_add (X Y : MMClass) (A B : Set MMClass) :
    |boxInfDist X A - boxInfDist X B| ≤ 2 * dist X Y + |boxInfDist Y A - boxInfDist Y B| := by
  have h1 := abs_sub_le_iff.mp (abs_boxInfDist_sub_le X Y A)
  have h2 := abs_sub_le_iff.mp (abs_boxInfDist_sub_le X Y B)
  have hY := abs_le.mp (le_rfl : |boxInfDist Y A - boxInfDist Y B| ≤ _)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Convergence in `(Pyramid, Pyramid.weakTop)` along any filter `l` holds if and only if
`boxInfDist T (P i)` converges to `boxInfDist T P₀` for every finite `T : MMClass`. -/
theorem tendsto_weakTop_iff_tendsto_finite_coords {ι : Type*} {l : Filter ι}
    {P : ι → Pyramid} {P₀ : Pyramid} :
    Tendsto P l (𝓝 P₀) ↔
      ∀ T : MMClass, T.IsFinite →
        Tendsto (fun i ↦ boxInfDist T (P i : Set MMClass)) l
          (𝓝 (boxInfDist T (P₀ : Set MMClass))) := by
  rw [Pyramid.tendsto_weakTop_iff]
  refine ⟨fun h T _ ↦ h T, fun h X ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T, hXT, hTfin⟩ := Metric.dense_iff.mp MMClass.dense_isFinite X (ε / 3) (by positivity)
  rw [Metric.mem_ball, dist_comm] at hXT
  filter_upwards [(Metric.tendsto_nhds.mp (h T hTfin)) (ε / 3) (by positivity)] with i hi
  rw [Real.dist_eq] at hi ⊢
  have htri := abs_boxInfDist_sub_le_two_mul_dist_add X T (P i : Set MMClass) (P₀ : Set MMClass)
  linarith

/-- Weak sequential convergence of pyramids holds if and only if `boxInfDist T (P n)` converges
to `boxInfDist T P₀` for every finite `T : MMClass`. -/
theorem isWeakLimit_iff_tendsto_finite_coords {P : ℕ → Pyramid} {P₀ : Pyramid} :
    Pyramid.IsWeakLimit atTop P P₀ ↔
      ∀ T : MMClass, T.IsFinite →
        Tendsto (fun n ↦ boxInfDist T (P n : Set MMClass)) atTop
          (𝓝 (boxInfDist T (P₀ : Set MMClass))) :=
  Pyramid.tendsto_weakTop_iff_isWeakLimit.symm.trans tendsto_weakTop_iff_tendsto_finite_coords

/-- Three-way equivalence for sequences of pyramids between weak convergence, convergence of all
`boxInfDist X` coordinates, and convergence of all finite-space `boxInfDist T` coordinates. -/
theorem thm_coordinates_weak (P : ℕ → Pyramid) (P₀ : Pyramid) :
    List.TFAE [
      Pyramid.IsWeakLimit atTop P P₀,
      ∀ X : MMClass, Tendsto (fun n ↦ boxInfDist X (P n : Set MMClass)) atTop
        (𝓝 (boxInfDist X (P₀ : Set MMClass))),
      ∀ T : MMClass, T.IsFinite →
        Tendsto (fun n ↦ boxInfDist T (P n : Set MMClass)) atTop
          (𝓝 (boxInfDist T (P₀ : Set MMClass)))
    ] := by
  tfae_have 1 ↔ 2 :=
    Pyramid.tendsto_weakTop_iff_isWeakLimit.symm.trans Pyramid.tendsto_weakTop_iff
  tfae_have 1 ↔ 3 := isWeakLimit_iff_tendsto_finite_coords
  tfae_finish

/-! ### Metric Tail Bounds and Topology of `dFin` -/

/-- Uniform tail estimate on normalized coordinate differences for finite mm-spaces with
`#T > k` or `diam T > k`. -/
theorem metric_tail (A B : DownwardFamily) {k : ℕ} (hk : 1 ≤ k) {T : MMClass}
    (hT : T.IsFinite) (hbig : k < T.supportCard ∨ (k : ℝ) < T.diam) :
    |boxInfDist T (A : Set MMClass) - boxInfDist T (B : Set MMClass)| /
      ((T.supportCard : ℝ) + T.diam) ≤ (1 : ℝ) / k := by
  have hA0 : 0 ≤ boxInfDist T (A : Set MMClass) := boxInfDist_nonneg
  have hA1 : boxInfDist T (A : Set MMClass) ≤ 1 := boxInfDist_le_one_of_point_mem A.point_mem
  have hB0 : 0 ≤ boxInfDist T (B : Set MMClass) := boxInfDist_nonneg
  have hB1 : boxInfDist T (B : Set MMClass) ≤ 1 := boxInfDist_le_one_of_point_mem B.point_mem
  have habs : |boxInfDist T (A : Set MMClass) - boxInfDist T (B : Set MMClass)| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hw_ge : (k : ℝ) ≤ (T.supportCard : ℝ) + T.diam := by
    rcases hbig with hcard | hdiam
    · have hk1 : (k : ℝ) ≤ T.supportCard := by exact_mod_cast hcard.le
      linarith [MMClass.diam_nonneg T]
    · have hc0 : (0 : ℝ) ≤ T.supportCard := Nat.cast_nonneg _
      linarith
  have hw_pos : 0 < (T.supportCard : ℝ) + T.diam :=
    zero_lt_one.trans_le (MMClass.one_le_supportCard_add_diam_of_isFinite hT)
  calc
    |boxInfDist T (A : Set MMClass) - boxInfDist T (B : Set MMClass)| /
          ((T.supportCard : ℝ) + T.diam)
        ≤ 1 / ((T.supportCard : ℝ) + T.diam) := div_le_div_of_nonneg_right habs hw_pos.le
    _ ≤ 1 / k := one_div_le_one_div_of_le hk_pos hw_ge

/-- Supremum form of the uniform tail estimate outside `MMClass.finiteBounded k k`. -/
theorem sSup_metric_tail_le (A B : DownwardFamily) {k : ℕ} (hk : 1 ≤ k) :
    sSup {r : ℝ | ∃ T : MMClass, T.IsFinite ∧ (k < T.supportCard ∨ (k : ℝ) < T.diam) ∧
      r = |boxInfDist T (A : Set MMClass) - boxInfDist T (B : Set MMClass)| /
        ((T.supportCard : ℝ) + T.diam)} ≤ (1 : ℝ) / k := by
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨T, hT, hbig, rfl⟩
  exact metric_tail A B hk hT hbig

private lemma continuous_finiteCoordTop_apply {T : MMClass} (hT : T.IsFinite) :
    @Continuous DownwardFamily ℝ finiteCoordTop inferInstance
      (fun A ↦ boxInfDist T (A : Set MMClass)) := by
  rw [finiteCoordTop_def]
  exact @Continuous.comp DownwardFamily ({T' : MMClass // T'.IsFinite} → ℝ) ℝ
    (TopologicalSpace.induced _ _) Pi.topologicalSpace inferInstance _ _
    (continuous_apply ⟨T, hT⟩)
    (@continuous_induced_dom DownwardFamily ({T' : MMClass // T'.IsFinite} → ℝ)
      (fun A T' ↦ boxInfDist T'.1 (A : Set MMClass)) Pi.topologicalSpace)

/-- On `DownwardFamily`, the metric topology `dFinTop` coincides with the initial topology
`finiteCoordTop` generated by finite-space Box distance coordinates. -/
theorem dFinTop_eq_finiteCoordTop : dFinTop = finiteCoordTop := by
  refine le_antisymm ?_ ?_
  · let _ : MetricSpace DownwardFamily := dFinMetricSpace
    rw [dFinTop_def, ← continuous_id_iff_le, finiteCoordTop_def, continuous_induced_rng,
      continuous_pi_iff]
    intro T
    refine Metric.continuous_iff.mpr fun A ε hε ↦ ?_
    have hw : 0 < (T.1.supportCard : ℝ) + T.1.diam :=
      zero_lt_one.trans_le (MMClass.one_le_supportCard_add_diam_of_isFinite T.2)
    refine ⟨ε / ((T.1.supportCard : ℝ) + T.1.diam), div_pos hε hw, fun B hB ↦ ?_⟩
    rw [dFinMetricSpace_dist] at hB
    rw [Real.dist_eq]
    have hle := abs_boxInfDist_sub_le_mul_dFin B A T.2
    calc
      |boxInfDist T.1 (B : Set MMClass) - boxInfDist T.1 (A : Set MMClass)|
          ≤ ((T.1.supportCard : ℝ) + T.1.diam) * dFin B A := hle
      _ < ((T.1.supportCard : ℝ) + T.1.diam) * (ε / ((T.1.supportCard : ℝ) + T.1.diam)) :=
          mul_lt_mul_of_pos_left hB hw
      _ = ε := mul_div_cancel₀ ε hw.ne'
  · rw [← @continuous_id_iff_le _ finiteCoordTop dFinTop,
      @continuous_iff_continuousAt _ _ finiteCoordTop dFinTop]
    intro A
    change @Tendsto DownwardFamily DownwardFamily id
      (@nhds _ finiteCoordTop A) (@nhds _ dFinTop A)
    rw [tendsto_dFinTop_iff, Metric.tendsto_nhds]
    intro ε hε
    let _ : TopologicalSpace DownwardFamily := finiteCoordTop
    let η : ℝ := ε / 4
    have hη : 0 < η := by positivity
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    let k : ℕ := n + 1
    have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le n)
    have hk_lt : (1 : ℝ) / k < η := by simpa [k] using hn
    have hK_comp : IsCompact (MMClass.finiteBounded k (k : ℝ)) :=
      MMClass.isCompact_finiteBounded k (k : ℝ)
    obtain ⟨F, hFK, hF_fin, hF_cov⟩ := hK_comp.elim_finite_subcover_image
      (c := fun T ↦ Metric.ball T η) (fun _ _ ↦ Metric.isOpen_ball)
      (fun T _ ↦ Set.mem_biUnion (by assumption) (Metric.mem_ball_self hη))
    have hcoord_cont (T₀ : MMClass) (hT₀ : T₀ ∈ F) :
        Continuous (fun B : DownwardFamily ↦ boxInfDist T₀ (B : Set MMClass)) := by
      have hT₀_fin : T₀.IsFinite := by
        obtain ⟨A₀, rfl, hfin, _, _⟩ := by
          simpa [MMClass.finiteBounded_def] using hFK hT₀
        exact hfin
      exact continuous_finiteCoordTop_apply hT₀_fin
    let U : Set DownwardFamily :=
      ⋂ T₀ ∈ F, {B : DownwardFamily |
        |boxInfDist T₀ (B : Set MMClass) - boxInfDist T₀ (A : Set MMClass)| < η}
    have hU_mem : U ∈ 𝓝 A := by
      refine (Filter.biInter_mem hF_fin).mpr fun T₀ hT₀ ↦ ?_
      have hopen : IsOpen ((fun B : DownwardFamily ↦ boxInfDist T₀ (B : Set MMClass)) ⁻¹'
          Metric.ball (boxInfDist T₀ (A : Set MMClass)) η) :=
        Metric.isOpen_ball.preimage (hcoord_cont T₀ hT₀)
      have hmem : A ∈ (fun B : DownwardFamily ↦ boxInfDist T₀ (B : Set MMClass)) ⁻¹'
          Metric.ball (boxInfDist T₀ (A : Set MMClass)) η := by
        simpa [Metric.mem_ball] using hη
      have heq : {B : DownwardFamily |
            |boxInfDist T₀ (B : Set MMClass) - boxInfDist T₀ (A : Set MMClass)| < η} =
          (fun B : DownwardFamily ↦ boxInfDist T₀ (B : Set MMClass)) ⁻¹'
            Metric.ball (boxInfDist T₀ (A : Set MMClass)) η := by
        ext B
        simp [Metric.mem_ball, Real.dist_eq]
      rw [heq]
      exact hopen.mem_nhds hmem
    filter_upwards [hU_mem] with B hB
    dsimp only [id_eq]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dFin_nonneg B A)]
    have hd_le : dFin B A ≤ 3 * η := by
      refine dFin_le fun T hT ↦ ?_
      by_cases hbig : k < T.supportCard ∨ (k : ℝ) < T.diam
      · exact (metric_tail B A hk1 hT hbig).trans (by linarith)
      · have hnot : T.supportCard ≤ k ∧ T.diam ≤ (k : ℝ) := by
          push Not at hbig
          exact hbig
        have hTK : T ∈ MMClass.finiteBounded k (k : ℝ) := by
          induction T using MMClass.ind with | _ T₀ =>
          rw [MMClass.finiteBounded_def]
          refine ⟨T₀, rfl, hT, hnot.1, fun x y ↦ ?_⟩
          exact (MMClass.dist_le_diam_of_isFinite hT x y).trans hnot.2
        obtain ⟨T₀, hT₀F, hTT₀⟩ := Set.mem_iUnion₂.mp (hF_cov hTK)
        rw [Metric.mem_ball] at hTT₀
        have hBA_T₀ : |boxInfDist T₀ (B : Set MMClass) - boxInfDist T₀ (A : Set MMClass)| < η :=
          by simpa [U] using Set.mem_iInter₂.mp hB T₀ hT₀F
        have htri := abs_boxInfDist_sub_le_two_mul_dist_add T T₀
          (B : Set MMClass) (A : Set MMClass)
        have hw : 1 ≤ (T.supportCard : ℝ) + T.diam :=
          MMClass.one_le_supportCard_add_diam_of_isFinite hT
        have hnum :
            |boxInfDist T (B : Set MMClass) - boxInfDist T (A : Set MMClass)| ≤ 3 * η := by
          linarith
        exact div_le_of_le_mul₀ (by positivity) (by positivity)
          (hnum.trans (le_mul_of_one_le_right (by positivity) hw))
    linarith [show η = ε / 4 from rfl]

/-- The topology induced on `Pyramid` by `finiteCoordTop` along `Pyramid.toDownwardFamily`
coincides with `Pyramid.weakTop`. -/
theorem finiteCoordTop_induced_eq_weakTop :
    finiteCoordTop.induced Pyramid.toDownwardFamily = Pyramid.weakTop := by
  refine le_antisymm ?_ ?_
  · let t : TopologicalSpace Pyramid := finiteCoordTop.induced Pyramid.toDownwardFamily
    rw [← @continuous_id_iff_le _ t Pyramid.weakTop]
    change @Continuous Pyramid Pyramid t Pyramid.instTopologicalSpace id
    rw [@Pyramid.continuous_weakTop_iff Pyramid t id]
    intro X
    rw [@continuous_iff_continuousAt _ _ t inferInstance]
    intro P₀
    change Tendsto (fun P : Pyramid ↦ boxInfDist X (P : Set MMClass)) (@nhds _ t P₀)
      (𝓝 (boxInfDist X (P₀ : Set MMClass)))
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨T, hXT, hTfin⟩ := Metric.dense_iff.mp MMClass.dense_isFinite X (ε / 3) (by positivity)
    rw [Metric.mem_ball, dist_comm] at hXT
    have hcont_T : @Continuous Pyramid ℝ t inferInstance
        (fun P ↦ boxInfDist T (P : Set MMClass)) := by
      have h1 := continuous_finiteCoordTop_apply hTfin
      have h2 : @Continuous Pyramid DownwardFamily t finiteCoordTop Pyramid.toDownwardFamily :=
        @continuous_induced_dom Pyramid DownwardFamily Pyramid.toDownwardFamily finiteCoordTop
      exact @Continuous.comp Pyramid DownwardFamily ℝ t finiteCoordTop inferInstance _ _ h1 h2
    filter_upwards [(Metric.tendsto_nhds.mp (hcont_T.continuousAt (x := P₀)))
      (ε / 3) (by positivity)] with P hP
    rw [Real.dist_eq] at hP ⊢
    have htri := abs_boxInfDist_sub_le_two_mul_dist_add X T (P : Set MMClass) (P₀ : Set MMClass)
    linarith
  · rw [← @continuous_id_iff_le _ Pyramid.weakTop
        (finiteCoordTop.induced Pyramid.toDownwardFamily),
      @continuous_induced_rng _ _ _ _ _ finiteCoordTop Pyramid.weakTop,
      finiteCoordTop_def,
      @continuous_induced_rng _ _ _ _ _ Pi.topologicalSpace Pyramid.weakTop,
      @continuous_pi_iff _ _ _ Pyramid.weakTop _]
    intro T
    exact Pyramid.continuous_boxInfDist T.1

/-- The topology induced on `Pyramid` by `dFinTop` along `Pyramid.toDownwardFamily` coincides
with `Pyramid.weakTop`. -/
theorem dFinTop_induced_eq_weakTop :
    dFinTop.induced Pyramid.toDownwardFamily = Pyramid.weakTop := by
  rw [dFinTop_eq_finiteCoordTop]
  exact finiteCoordTop_induced_eq_weakTop

/-- The topology of `pyramidDFinMetricSpace` on `Pyramid` coincides with `Pyramid.weakTop`. -/
theorem pyramidDFinMetricSpace_top_eq_weakTop :
    pyramidDFinMetricSpace.toUniformSpace.toTopologicalSpace = Pyramid.weakTop := by
  have h1 : pyramidDFinMetricSpace.toUniformSpace.toTopologicalSpace =
      dFinTop.induced Pyramid.toDownwardFamily := by
    let t₁ := pyramidDFinMetricSpace.toUniformSpace.toTopologicalSpace
    let t₂ := dFinTop.induced Pyramid.toDownwardFamily
    refine le_antisymm ?_ ?_
    · rw [← @continuous_id_iff_le _ t₁ t₂,
        @continuous_induced_rng _ _ _ _ _ dFinTop t₁, dFinTop_def]
      refine @Metric.continuous_iff Pyramid DownwardFamily
        pyramidDFinMetricSpace.toPseudoMetricSpace dFinMetricSpace.toPseudoMetricSpace
        Pyramid.toDownwardFamily |>.mpr fun P ε hε ↦ ⟨ε, hε, fun Q hQ ↦ ?_⟩
      rw [dFinMetricSpace_dist]
      change @dist Pyramid pyramidDFinMetricSpace.toDist Q P < ε at hQ
      rwa [pyramidDFinMetricSpace_dist] at hQ
    · rw [← @continuous_id_iff_le _ t₂ t₁]
      rw [@continuous_def _ _ t₂ t₁]
      intro s hs
      dsimp only [Set.preimage_id_eq, id_eq]
      rw [@isOpen_iff_mem_nhds _ t₂ s]
      intro P hP
      have hs' := (@Metric.isOpen_iff Pyramid pyramidDFinMetricSpace.toPseudoMetricSpace s).mp hs
      obtain ⟨ε, hε, hball⟩ := hs' P hP
      let B : Set DownwardFamily :=
        @Metric.ball DownwardFamily dFinMetricSpace.toPseudoMetricSpace P.toDownwardFamily ε
      have hopen : @IsOpen Pyramid t₂ (Pyramid.toDownwardFamily ⁻¹' B) := by
        have hball_open : @IsOpen DownwardFamily dFinTop B := by
          rw [dFinTop_def]
          exact @Metric.isOpen_ball DownwardFamily dFinMetricSpace.toPseudoMetricSpace
            P.toDownwardFamily ε
        exact @IsOpen.preimage Pyramid DownwardFamily t₂ dFinTop Pyramid.toDownwardFamily
          (@continuous_induced_dom Pyramid DownwardFamily Pyramid.toDownwardFamily dFinTop)
          B hball_open
      have hmem : P ∈ Pyramid.toDownwardFamily ⁻¹' B := by
        change @dist DownwardFamily dFinMetricSpace.toDist
          P.toDownwardFamily P.toDownwardFamily < ε
        rw [dFinMetricSpace_dist, dFin_self]
        exact hε
      have hsub : Pyramid.toDownwardFamily ⁻¹' B ⊆ s := by
        intro Q hQ
        apply hball
        change @dist Pyramid pyramidDFinMetricSpace.toDist Q P < ε
        rw [pyramidDFinMetricSpace_dist]
        change @dist DownwardFamily dFinMetricSpace.toDist
          Q.toDownwardFamily P.toDownwardFamily < ε at hQ
        rwa [dFinMetricSpace_dist] at hQ
      exact Filter.mem_of_superset (@IsOpen.mem_nhds Pyramid t₂ P _ hopen hmem) hsub
  exact h1.trans dFinTop_induced_eq_weakTop

/-- Identification of the `dFin` metric topology with `finiteCoordTop` on `DownwardFamily` and
with `Pyramid.weakTop` on `Pyramid`. -/
theorem prop_metric_topology :
    dFinTop = finiteCoordTop ∧ dFinTop.induced Pyramid.toDownwardFamily = Pyramid.weakTop :=
  ⟨dFinTop_eq_finiteCoordTop, dFinTop_induced_eq_weakTop⟩

/-- Main metric characterization: `dFinMetricSpace` is a metric space with distance `dFin`,
its topology equals `finiteCoordTop` on `DownwardFamily`, and its restriction to `Pyramid`
coincides with `Pyramid.weakTop`. -/
theorem thm_intro_metric :
    (∀ A B : DownwardFamily, @dist DownwardFamily dFinMetricSpace.toDist A B = dFin A B) ∧
      dFinTop = finiteCoordTop ∧
      pyramidDFinMetricSpace.toUniformSpace.toTopologicalSpace = Pyramid.weakTop :=
  ⟨dFinMetricSpace_dist, dFinTop_eq_finiteCoordTop, pyramidDFinMetricSpace_top_eq_weakTop⟩

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity of `dFin`: there exist two closed downward families at strictly positive `dFin`
distance. -/
theorem exists_nondegenerate_dFin_pos : ∃ A B : DownwardFamily, 0 < dFin A B := by
  let δ₀ : ProbabilityMeasure ℝ := ⟨Measure.dirac (0 : ℝ), inferInstance⟩
  let μ : Measure ℝ :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ENNReal.inv_two_add_inv_two]⟩
  let ν : ProbabilityMeasure ℝ := ⟨μ, hμ_prob⟩
  let A : DownwardFamily := (Pyramid.associated MMClass.point).toDownwardFamily
  let B : DownwardFamily := (Pyramid.associated (MMClass.ofProbMeasure ν)).toDownwardFamily
  have hdiam_pt : MMClass.point.diam = 0 := by
    have hpt : MMClass.point = MMClass.ofProbMeasure δ₀ := MMClass.point_def
    rw [hpt, MMClass.ofProbMeasure_def, MMClass.diam_mk, FullProbMMSpace.diam_def]
    refine le_antisymm (Metric.diam_le_of_forall_dist_le (C := 0) le_rfl fun x _ y _ ↦ ?_)
      Metric.diam_nonneg
    let ι₀ := FullProbMMSpace.ofProbMeasureInclusion δ₀
    have hrange := FullProbMMSpace.range_ofProbMeasureInclusion δ₀
    have hsupp_pt : (δ₀ : Measure ℝ).support ⊆ ({(0 : ℝ)} : Set ℝ) := by
      refine Measure.support_subset_of_isClosed isClosed_singleton ?_
      rw [mem_ae_iff]
      simp [δ₀, Measure.dirac_apply' _ isClosed_singleton.measurableSet.compl]
    have hx0 : ι₀ x = 0 := by
      have hx : ι₀ x ∈ ({(0 : ℝ)} : Set ℝ) := hsupp_pt (hrange ▸ ⟨x, rfl⟩)
      simpa using hx
    have hy0 : ι₀ y = 0 := by
      have hy : ι₀ y ∈ ({(0 : ℝ)} : Set ℝ) := hsupp_pt (hrange ▸ ⟨y, rfl⟩)
      simpa using hy
    rw [← (FullProbMMSpace.ofProbMeasureInclusion_isometry δ₀).dist_eq x y, hx0, hy0, dist_self]
  have hdiam_two : 1 ≤ (MMClass.ofProbMeasure ν).diam := by
    rw [MMClass.ofProbMeasure_def, MMClass.diam_mk, FullProbMMSpace.diam_def]
    let ι := FullProbMMSpace.ofProbMeasureInclusion ν
    have hrange := FullProbMMSpace.range_ofProbMeasureInclusion ν
    have hsupp_sub : (ν : Measure ℝ).support ⊆ ({(0 : ℝ), 1} : Set ℝ) := by
      refine Measure.support_subset_of_isClosed (Set.toFinite ({(0 : ℝ), 1} : Set ℝ)).isClosed ?_
      rw [mem_ae_iff]
      change μ ({(0 : ℝ), 1} : Set ℝ)ᶜ = 0
      have hm : MeasurableSet ({(0 : ℝ), 1} : Set ℝ)ᶜ :=
        (Set.toFinite ({(0 : ℝ), 1} : Set ℝ)).isClosed.measurableSet.compl
      simp [μ, Measure.dirac_apply' _ hm]
    have hmem_supp : ∀ a ∈ ({(0 : ℝ), 1} : Set ℝ), a ∈ (ν : Measure ℝ).support := by
      intro a ha
      by_contra hna
      rw [Measure.notMem_support_iff, Filter.eventually_smallSets] at hna
      obtain ⟨s, hs, h0⟩ := hna
      obtain ⟨O, hO_sub, hO_open, haO⟩ := _root_.mem_nhds_iff.mp hs
      have hνO : (ν : Measure ℝ) O = 0 := h0 O hO_sub
      change μ O = 0 at hνO
      simp only [μ, add_apply, smul_apply, smul_eq_mul] at hνO
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · have h1 : Measure.dirac (0 : ℝ) O = 1 := by
          rw [Measure.dirac_apply' _ hO_open.measurableSet, Set.indicator_of_mem haO,
            Pi.one_apply]
        rw [h1, mul_one] at hνO
        have hpos : (0 : ℝ≥0∞) < 2⁻¹ := by norm_num
        have : (2⁻¹ : ℝ≥0∞) ≤ 0 := hνO ▸ le_self_add
        exact (hpos.trans_le this).false
      · have h1 : Measure.dirac (1 : ℝ) O = 1 := by
          rw [Measure.dirac_apply' _ hO_open.measurableSet, Set.indicator_of_mem haO,
            Pi.one_apply]
        rw [h1, mul_one] at hνO
        have hpos : (0 : ℝ≥0∞) < 2⁻¹ := by norm_num
        have : (2⁻¹ : ℝ≥0∞) ≤ 0 := hνO ▸ le_add_self
        exact (hpos.trans_le this).false
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, ι x₀ = 0 := by
      have h0 : (0 : ℝ) ∈ Set.range ι := hrange ▸ hmem_supp 0 (by simp)
      exact h0
    obtain ⟨x₁, hx₁⟩ : ∃ x₁, ι x₁ = 1 := by
      have h1 : (1 : ℝ) ∈ Set.range ι := hrange ▸ hmem_supp 1 (by simp)
      exact h1
    have hbdd :
        Bornology.IsBounded (Set.univ : Set (FullProbMMSpace.ofProbMeasure ν).carrier) := by
      refine Metric.isBounded_iff.mpr ⟨1, fun x _ y _ ↦ ?_⟩
      rw [← (FullProbMMSpace.ofProbMeasureInclusion_isometry ν).dist_eq x y]
      have hx : ι x ∈ ({(0 : ℝ), 1} : Set ℝ) := hsupp_sub (hrange ▸ ⟨x, rfl⟩)
      have hy : ι y ∈ ({(0 : ℝ), 1} : Set ℝ) := hsupp_sub (hrange ▸ ⟨y, rfl⟩)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      change dist (ι x) (ι y) ≤ 1
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
        simp [hx, hy]
    have hle := Metric.dist_le_diam_of_mem hbdd (Set.mem_univ x₀) (Set.mem_univ x₁)
    rw [← (FullProbMMSpace.ofProbMeasureInclusion_isometry ν).dist_eq x₀ x₁, hx₀, hx₁,
      Real.dist_eq, zero_sub, abs_neg, abs_one] at hle
    exact hle
  refine ⟨A, B, (dFin_nonneg A B).lt_of_ne' fun h0 ↦ ?_⟩
  have hAB : A = B := dFin_eq_zero_iff.mp h0
  have hX : MMClass.point = MMClass.ofProbMeasure ν :=
    Pyramid.associated_injective (Pyramid.toDownwardFamily_injective hAB)
  have hdiam_eq : MMClass.point.diam = (MMClass.ofProbMeasure ν).diam := congrArg MMClass.diam hX
  linarith

end Papers.arxiv_2610_27795

end
