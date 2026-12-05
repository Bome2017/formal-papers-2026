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

public import Papers.arxiv_2610_27795.FiniteMetric

/-!
# Section 3: Fell, Wijsman, and Painlevé–Kuratowski Topologies (`arXiv:2610.27795v1`)

This module formalizes Section 3 (`sec:hyperspace`) and the corresponding introductory results
(`thm:intro-hyperspace`, `cor:intro-hyperspace-embedding`, `prop:intro-associated-completion`)
of Yokota (`arXiv:2610.27795v1`) under standard Lean axioms:

- `relFellTop_eq_restrWijsmanTop`, `restrWijsmanTop_eq_finiteCoordTop`, `relFellTop_eq_dFinTop`,
  `restrWijsmanTop_eq_dFinTop`, `thm_hyperspace_topologies`, `thm_intro_hyperspace`: coincidence of
  the relative Fell topology, the restricted Wijsman topology, the finite-coordinate topology, and
  the `dFin` metric topology on `DownwardFamily`.
- `isEmbedding_toCloseds_fell`, `isEmbedding_toCloseds_wijsman`, `cor_hyperspace_embedding`,
  `cor_intro_hyperspace_embedding`: topological embedding of `(Pyramid, Pyramid.weakTop)` into
  `NonemptyCloseds MMClass` for both the Fell and Wijsman hypertopologies.
- `isClosed_range_toCloseds_fell`, `isClosed_range_toCloseds_wijsman`, `thm_downward_fell_closed`:
  closedness of `DownwardFamily` inside `NonemptyCloseds MMClass` for both topologies, together
  with the witness `exists_nonemptyClosed_not_downward` showing proper containment.
- `liNet`, `lsNet`, `IsPKNetLimit`, `isPKNetLimit_iff_isPainleveKuratowskiLimit`,
  `cor_downward_kp`: Painlevé–Kuratowski net convergence and its equivalence with Fell, Wijsman,
  and `dFin` convergence on `DownwardFamily`.
- `isClosed_range_toCloseds_tauK`, `tauK_induced_eq_relFellTop`: closedness of `DownwardFamily`
  in the full Painlevé–Kuratowski hyperspace `(Closeds MMClass, tau_K)` and identification of the
  subspace topology induced by `tau_K` with `relFellTop`.
- `associatedEmbedding`, `isometry_associatedEmbedding`, `topology_pyramidDFin_eq_weakTop`,
  `denseRange_associatedEmbedding`, `compactSpace_pyramidDFin`, `completeSpace_pyramidDFin`,
  `prop_associated_completion`, `prop_intro_associated_completion`: isometric embedding of
  `PullbackMMClass` into the compact complete space `PyramidDFin` as its completion.

## Source correspondence

- Compiled source: `pyramid-hyperspace-topology_en.tex` (`arXiv:2610.27795v1`):
  - `\label{thm:hyperspace-topologies}`, `\label{thm:intro-hyperspace}`:
    `relFellTop_eq_restrWijsmanTop`, `restrWijsmanTop_eq_finiteCoordTop`,
    `relFellTop_eq_dFinTop`, `restrWijsmanTop_eq_dFinTop`, `thm_hyperspace_topologies`,
    `thm_intro_hyperspace`.
  - `\label{cor:hyperspace-embedding}`, `\label{cor:intro-hyperspace-embedding}`:
    `isEmbedding_toCloseds_fell`, `isEmbedding_toCloseds_wijsman`, `cor_hyperspace_embedding`,
    `cor_intro_hyperspace_embedding`.
  - `\label{thm:downward-fell-closed}`: `isClosed_range_toCloseds_fell`,
    `isClosed_range_toCloseds_wijsman`, `thm_downward_fell_closed`.
  - `\label{def:kp-convergence}`, `\label{cor:downward-kp}`: `liNet`, `lsNet`, `IsPKNetLimit`,
    `isPKNetLimit_iff_isPainleveKuratowskiLimit`, `cor_downward_kp`.
  - `\label{cor:downward-tau-k-closed}`, `\label{cor:downward-tau-k-fell}`:
    `isClosed_range_toCloseds_tauK`, `tauK_induced_eq_relFellTop`.
  - `\label{prop:associated-completion}`, `\label{prop:intro-associated-completion}`:
    `associatedEmbedding`, `isometry_associatedEmbedding`, `topology_pyramidDFin_eq_weakTop`,
    `denseRange_associatedEmbedding`, `compactSpace_pyramidDFin`, `completeSpace_pyramidDFin`,
    `prop_associated_completion`, `prop_intro_associated_completion`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_27795

open Filter Metric MeasureTheory MetricMeasure PaperLib Set Topology
open scoped Topology

/-! ### Comparison of Fell, Wijsman, Finite-Coordinate, and `dFin` Topologies -/

private lemma continuous_relFellTop_boxInfDist {T : MMClass} (hT : T.IsFinite) :
    @Continuous DownwardFamily ℝ relFellTop inferInstance
      (fun A ↦ boxInfDist T (A : Set MMClass)) := by
  have hlt_open (r : ℝ) :
      @IsOpen DownwardFamily relFellTop
        {A : DownwardFamily | boxInfDist T (A : Set MMClass) < r} := by
    by_cases hr : 0 < r
    · have hEq : {A : DownwardFamily | boxInfDist T (A : Set MMClass) < r} =
          DownwardFamily.toCloseds ⁻¹' TopologicalSpace.NonemptyCloseds.hit (Metric.ball T r) := by
        ext A
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, TopologicalSpace.NonemptyCloseds.mem_hit,
          DownwardFamily.coe_toCloseds, boxInfDist_def, Metric.infDist_lt_iff A.nonempty,
          Set.Nonempty, Set.mem_inter_iff, Metric.mem_ball, dist_comm]
      rw [hEq, relFellTop_def]
      exact @IsOpen.preimage DownwardFamily (TopologicalSpace.NonemptyCloseds MMClass)
        ((TopologicalSpace.NonemptyCloseds.fell MMClass).induced DownwardFamily.toCloseds)
        (TopologicalSpace.NonemptyCloseds.fell MMClass) DownwardFamily.toCloseds
        (@continuous_induced_dom DownwardFamily (TopologicalSpace.NonemptyCloseds MMClass)
          DownwardFamily.toCloseds (TopologicalSpace.NonemptyCloseds.fell MMClass))
        _ (TopologicalSpace.NonemptyCloseds.isOpen_fell_hit Metric.isOpen_ball)
    · have hEq : {A : DownwardFamily | boxInfDist T (A : Set MMClass) < r} = ∅ := by
        ext A
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (le_of_not_gt hr).trans boxInfDist_nonneg
      rw [hEq]
      exact @isOpen_empty _ relFellTop
  have hgt_open (r : ℝ) :
      @IsOpen DownwardFamily relFellTop
        {A : DownwardFamily | r < boxInfDist T (A : Set MMClass)} := by
    let K : Set MMClass := cubeClassOf T ∩ Metric.closedBall T r
    have hK_comp : IsCompact K := (isCompact_cubeClassOf T).inter_right Metric.isClosed_closedBall
    have hEq : {A : DownwardFamily | r < boxInfDist T (A : Set MMClass)} =
        DownwardFamily.toCloseds ⁻¹' TopologicalSpace.NonemptyCloseds.miss Kᶜ := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, TopologicalSpace.NonemptyCloseds.mem_miss,
        DownwardFamily.coe_toCloseds, Set.subset_compl_iff_disjoint_right, Set.disjoint_left]
      constructor
      · intro hrA Z hZA hZK
        exact absurd ((hrA.trans_le (boxInfDist_le_dist_of_mem hZA)).trans_le (by
          simpa [K, Metric.mem_closedBall, dist_comm] using hZK.2)) (lt_irrefl r)
      · intro hdisj
        obtain ⟨Z, hZ, hZeq, _⟩ := thm_compact_attainment A hT
        rw [← hZeq]
        by_contra hle
        push Not at hle
        exact hdisj hZ.1 ⟨hZ.2, by simpa [Metric.mem_closedBall, dist_comm] using hle⟩
    rw [hEq, relFellTop_def]
    exact @IsOpen.preimage DownwardFamily (TopologicalSpace.NonemptyCloseds MMClass)
      ((TopologicalSpace.NonemptyCloseds.fell MMClass).induced DownwardFamily.toCloseds)
      (TopologicalSpace.NonemptyCloseds.fell MMClass) DownwardFamily.toCloseds
      (@continuous_induced_dom DownwardFamily (TopologicalSpace.NonemptyCloseds MMClass)
        DownwardFamily.toCloseds (TopologicalSpace.NonemptyCloseds.fell MMClass))
      _ (TopologicalSpace.NonemptyCloseds.isOpen_fell_miss_compl hK_comp)
  let _ : TopologicalSpace DownwardFamily := relFellTop
  rw [continuous_iff_continuousAt]
  intro A
  change Tendsto (fun B : DownwardFamily ↦ boxInfDist T (B : Set MMClass)) (𝓝 A)
    (𝓝 (boxInfDist T (A : Set MMClass)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let U : Set DownwardFamily :=
    {B | boxInfDist T (A : Set MMClass) - ε < boxInfDist T (B : Set MMClass)} ∩
    {B | boxInfDist T (B : Set MMClass) < boxInfDist T (A : Set MMClass) + ε}
  have hU_open : IsOpen U := (hgt_open _).inter (hlt_open _)
  have hAU : A ∈ U := ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
  filter_upwards [hU_open.mem_nhds hAU] with B hB
  obtain ⟨hB1, hB2⟩ := hB
  change boxInfDist T (A : Set MMClass) - ε < boxInfDist T (B : Set MMClass) at hB1
  change boxInfDist T (B : Set MMClass) < boxInfDist T (A : Set MMClass) + ε at hB2
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

private lemma continuous_finiteCoordTop_boxInfDist (X : MMClass) :
    @Continuous DownwardFamily ℝ finiteCoordTop inferInstance
      (fun A ↦ boxInfDist X (A : Set MMClass)) := by
  let _ : TopologicalSpace DownwardFamily := finiteCoordTop
  rw [continuous_iff_continuousAt]
  intro A
  change Tendsto (fun B : DownwardFamily ↦ boxInfDist X (B : Set MMClass)) (𝓝 A)
    (𝓝 (boxInfDist X (A : Set MMClass)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T, hXT, hTfin⟩ := Metric.dense_iff.mp MMClass.dense_isFinite X (ε / 3) (by positivity)
  rw [Metric.mem_ball, dist_comm] at hXT
  have hcont_T : @Continuous DownwardFamily ℝ finiteCoordTop inferInstance
      (fun B : DownwardFamily ↦ boxInfDist T (B : Set MMClass)) := by
    rw [finiteCoordTop_def]
    exact @Continuous.comp DownwardFamily ({T' : MMClass // T'.IsFinite} → ℝ) ℝ
      (TopologicalSpace.induced _ _) Pi.topologicalSpace inferInstance _ _
      (continuous_apply ⟨T, hTfin⟩)
      (@continuous_induced_dom DownwardFamily ({T' : MMClass // T'.IsFinite} → ℝ)
        (fun B T' ↦ boxInfDist T'.1 (B : Set MMClass)) Pi.topologicalSpace)
  filter_upwards [(Metric.tendsto_nhds.mp (hcont_T.continuousAt (x := A)))
    (ε / 3) (by positivity)] with B hB
  rw [Real.dist_eq] at hB ⊢
  have htri := abs_boxInfDist_sub_le_two_mul_dist_add X T (B : Set MMClass) (A : Set MMClass)
  linarith

private lemma restrWijsmanTop_le_relFellTop : restrWijsmanTop ≤ relFellTop := by
  rw [restrWijsmanTop_def, relFellTop_def]
  exact induced_mono TopologicalSpace.NonemptyCloseds.wijsman_le_fell

private lemma relFellTop_le_finiteCoordTop : relFellTop ≤ finiteCoordTop := by
  rw [← @continuous_id_iff_le _ relFellTop finiteCoordTop, finiteCoordTop_def,
    @continuous_induced_rng _ _ _ _ _ Pi.topologicalSpace relFellTop,
    @continuous_pi_iff _ _ _ relFellTop _]
  intro T
  exact continuous_relFellTop_boxInfDist T.2

private lemma finiteCoordTop_le_restrWijsmanTop : finiteCoordTop ≤ restrWijsmanTop := by
  rw [← @continuous_id_iff_le _ finiteCoordTop restrWijsmanTop, restrWijsmanTop_eq_induced_all,
    @continuous_induced_rng _ _ _ _ _ Pi.topologicalSpace finiteCoordTop,
    @continuous_pi_iff _ _ _ finiteCoordTop _]
  intro X
  exact continuous_finiteCoordTop_boxInfDist X

/-- On `DownwardFamily`, the relative Fell topology coincides with the restricted Wijsman
topology. -/
theorem relFellTop_eq_restrWijsmanTop : relFellTop = restrWijsmanTop :=
  le_antisymm (relFellTop_le_finiteCoordTop.trans finiteCoordTop_le_restrWijsmanTop)
    restrWijsmanTop_le_relFellTop

/-- On `DownwardFamily`, the restricted Wijsman topology coincides with `finiteCoordTop`. -/
theorem restrWijsmanTop_eq_finiteCoordTop : restrWijsmanTop = finiteCoordTop :=
  le_antisymm (restrWijsmanTop_le_relFellTop.trans relFellTop_le_finiteCoordTop)
    finiteCoordTop_le_restrWijsmanTop

/-- On `DownwardFamily`, the relative Fell topology coincides with `dFinTop`. -/
theorem relFellTop_eq_dFinTop : relFellTop = dFinTop :=
  relFellTop_eq_restrWijsmanTop.trans
    (restrWijsmanTop_eq_finiteCoordTop.trans dFinTop_eq_finiteCoordTop.symm)

/-- On `DownwardFamily`, the restricted Wijsman topology coincides with `dFinTop`. -/
theorem restrWijsmanTop_eq_dFinTop : restrWijsmanTop = dFinTop :=
  restrWijsmanTop_eq_finiteCoordTop.trans dFinTop_eq_finiteCoordTop.symm

/-- On `DownwardFamily`, the relative Fell topology, the restricted Wijsman topology, and
`dFinTop` all coincide. -/
theorem thm_hyperspace_topologies :
    relFellTop = restrWijsmanTop ∧ restrWijsmanTop = dFinTop :=
  ⟨relFellTop_eq_restrWijsmanTop, restrWijsmanTop_eq_dFinTop⟩

/-- Introductory hyperspace theorem: on `DownwardFamily`, the relative Fell topology, the
restricted Wijsman topology, and `dFinTop` coincide pairwise. -/
theorem thm_intro_hyperspace :
    relFellTop = restrWijsmanTop ∧ restrWijsmanTop = dFinTop ∧ relFellTop = dFinTop :=
  ⟨relFellTop_eq_restrWijsmanTop, restrWijsmanTop_eq_dFinTop, relFellTop_eq_dFinTop⟩

/-! ### Topological Embedding of `Pyramid` into Ambient Hyperspaces -/

/-- The natural inclusion `Pyramid → NonemptyCloseds MMClass` is a topological embedding for the
ambient Fell topology. -/
theorem isEmbedding_toCloseds_fell :
    @Topology.IsEmbedding Pyramid (TopologicalSpace.NonemptyCloseds MMClass) Pyramid.weakTop
      (TopologicalSpace.NonemptyCloseds.fell MMClass) (fun P ↦ P.toCloseds) := by
  let _ : TopologicalSpace (TopologicalSpace.NonemptyCloseds MMClass) :=
    TopologicalSpace.NonemptyCloseds.fell MMClass
  refine ⟨⟨?_⟩, Pyramid.toCloseds_injective⟩
  rw [weakTop_eq_induced_restrWijsmanTop, ← relFellTop_eq_restrWijsmanTop, relFellTop_def,
    induced_compose]
  rfl

/-- The natural inclusion `Pyramid → NonemptyCloseds MMClass` is a topological embedding for the
ambient Wijsman topology. -/
theorem isEmbedding_toCloseds_wijsman :
    @Topology.IsEmbedding Pyramid (TopologicalSpace.NonemptyCloseds MMClass) Pyramid.weakTop
      (TopologicalSpace.NonemptyCloseds.wijsman MMClass) (fun P ↦ P.toCloseds) :=
  let _ : TopologicalSpace (TopologicalSpace.NonemptyCloseds MMClass) :=
    TopologicalSpace.NonemptyCloseds.wijsman MMClass
  ⟨⟨Pyramid.weakTop_def⟩, Pyramid.toCloseds_injective⟩

/-- The inclusion of `Pyramid` into `NonemptyCloseds MMClass` is a topological embedding for both
the ambient Fell and Wijsman topologies. -/
theorem cor_hyperspace_embedding :
    (@Topology.IsEmbedding Pyramid (TopologicalSpace.NonemptyCloseds MMClass) Pyramid.weakTop
      (TopologicalSpace.NonemptyCloseds.fell MMClass) (fun P ↦ P.toCloseds)) ∧
    (@Topology.IsEmbedding Pyramid (TopologicalSpace.NonemptyCloseds MMClass) Pyramid.weakTop
      (TopologicalSpace.NonemptyCloseds.wijsman MMClass) (fun P ↦ P.toCloseds)) :=
  ⟨isEmbedding_toCloseds_fell, isEmbedding_toCloseds_wijsman⟩

/-- Introductory embedding corollary: `(Pyramid, Pyramid.weakTop)` embeds into
`NonemptyCloseds MMClass` for both the Fell and Wijsman topologies. -/
theorem cor_intro_hyperspace_embedding :
    (@Topology.IsEmbedding Pyramid (TopologicalSpace.NonemptyCloseds MMClass) Pyramid.weakTop
      (TopologicalSpace.NonemptyCloseds.fell MMClass) (fun P ↦ P.toCloseds)) ∧
    (@Topology.IsEmbedding Pyramid (TopologicalSpace.NonemptyCloseds MMClass) Pyramid.weakTop
      (TopologicalSpace.NonemptyCloseds.wijsman MMClass) (fun P ↦ P.toCloseds)) :=
  cor_hyperspace_embedding

/-! ### Closedness of `DownwardFamily` in Ambient Hyperspaces -/

/-- `DownwardFamily` embeds as a closed subset of `NonemptyCloseds MMClass` for the ambient Fell
topology. -/
theorem isClosed_range_toCloseds_fell :
    @IsClosed (TopologicalSpace.NonemptyCloseds MMClass)
      (TopologicalSpace.NonemptyCloseds.fell MMClass) (Set.range DownwardFamily.toCloseds) := by
  let _ : TopologicalSpace (TopologicalSpace.NonemptyCloseds MMClass) :=
    TopologicalSpace.NonemptyCloseds.fell MMClass
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro A hAn
  have hndown : ¬ ∀ ⦃X Y : MMClass⦄,
      X ∈ (A : Set MMClass) → Y ≤ X → Y ∈ (A : Set MMClass) := by
    intro hdown
    exact hAn ⟨⟨A, hdown⟩, rfl⟩
  push Not at hndown
  obtain ⟨X, Y, hxA, hYX, hyA⟩ := hndown
  have hδ : 0 < boxInfDist Y (A : Set MMClass) :=
    (A.isClosed.notMem_iff_infDist_pos A.nonempty).mp hyA
  let δ : ℝ := boxInfDist Y (A : Set MMClass)
  obtain ⟨T, hTY, hTfin⟩ :=
    Metric.dense_iff.mp MMClass.dense_isFinite Y (δ / 3) (by positivity)
  rw [Metric.mem_ball] at hTY
  let e : ℝ := dist T Y
  have he0 : 0 ≤ e := dist_nonneg
  have he_lt : e < δ / 3 := hTY
  let b : ℝ := boxInfDist T (A : Set MMClass)
  have hb_ge : δ - e ≤ b := by
    have hsub := abs_le.mp (abs_boxInfDist_sub_le Y T (A : Set MMClass))
    have hed : dist Y T = e := dist_comm Y T
    linarith
  have heb : e < b := by linarith
  let r : ℝ := (e + b) / 2
  have hr : r = (e + b) / 2 := rfl
  have her : e < r := by linarith [hr]
  have hrb : r < b := by linarith [hr]
  let K : Set MMClass := cubeClassOf T ∩ Metric.closedBall T r
  let U : Set MMClass := Metric.ball X (r - e)
  have hK_comp : IsCompact K := (isCompact_cubeClassOf T).inter_right Metric.isClosed_closedBall
  let O : Set (TopologicalSpace.NonemptyCloseds MMClass) :=
    TopologicalSpace.NonemptyCloseds.miss Kᶜ ∩ TopologicalSpace.NonemptyCloseds.hit U
  have hO_open : IsOpen O :=
    (TopologicalSpace.NonemptyCloseds.isOpen_fell_miss_compl hK_comp).inter
      (TopologicalSpace.NonemptyCloseds.isOpen_fell_hit Metric.isOpen_ball)
  have hAO : A ∈ O := by
    refine ⟨?_, ⟨X, hxA, Metric.mem_ball_self (sub_pos.mpr her)⟩⟩
    rw [TopologicalSpace.NonemptyCloseds.mem_miss, Set.subset_compl_iff_disjoint_right,
      Set.disjoint_left]
    intro Z hZA hZK
    have hb_le : b ≤ dist T Z := boxInfDist_le_dist_of_mem hZA
    have hZr : dist T Z ≤ r := by simpa [K, Metric.mem_closedBall, dist_comm] using hZK.2
    linarith
  refine Filter.mem_of_superset (hO_open.mem_nhds hAO) ?_
  rintro C hCO ⟨B, rfl⟩
  obtain ⟨hBmiss, W, hWB, hWU⟩ := hCO
  rw [DownwardFamily.coe_toCloseds] at hWB
  rw [Metric.mem_ball] at hWU
  have htri1 : W.orientedBoxDist Y ≤ W.orientedBoxDist X + X.orientedBoxDist Y :=
    MMClass.orientedBoxDist_triangle W X Y
  have htri2 : W.orientedBoxDist T ≤ W.orientedBoxDist Y + Y.orientedBoxDist T :=
    MMClass.orientedBoxDist_triangle W Y T
  have hWX : W.orientedBoxDist X ≤ dist W X := MMClass.orientedBoxDist_le_boxDist W X
  have hXY : X.orientedBoxDist Y = 0 := (MMClass.orientedBoxDist_eq_zero_iff X Y).mpr hYX
  have hYT : Y.orientedBoxDist T ≤ dist Y T := MMClass.orientedBoxDist_le_boxDist Y T
  have hWT_lt : W.orientedBoxDist T < r := by
    have : dist Y T = e := dist_comm Y T
    linarith
  have hsub_assoc : (Pyramid.associated W : Set MMClass) ⊆ (B : Set MMClass) := by
    intro Z hZW
    exact B.downward_mem hWB (Pyramid.mem_associated_iff.mp hZW)
  have hinf_le : boxInfDist T (B : Set MMClass) ≤ W.orientedBoxDist T := by
    rw [prop_finite_coordinate W hTfin, boxInfDist_def, boxInfDist_def]
    exact Metric.infDist_le_infDist_of_subset hsub_assoc (Pyramid.associated W).nonempty
  obtain ⟨Z, hZ, hZT, _⟩ := thm_compact_attainment B hTfin
  have hZK : Z ∈ K := ⟨hZ.2, by simpa [Metric.mem_closedBall, dist_comm] using
    (hZT.symm ▸ hinf_le.trans_lt hWT_lt).le⟩
  rw [TopologicalSpace.NonemptyCloseds.mem_miss, DownwardFamily.coe_toCloseds] at hBmiss
  exact hBmiss hZ.1 hZK

/-- `DownwardFamily` embeds as a closed subset of `NonemptyCloseds MMClass` for the ambient
Wijsman topology. -/
theorem isClosed_range_toCloseds_wijsman :
    @IsClosed (TopologicalSpace.NonemptyCloseds MMClass)
      (TopologicalSpace.NonemptyCloseds.wijsman MMClass) (Set.range DownwardFamily.toCloseds) := by
  let _ : TopologicalSpace (TopologicalSpace.NonemptyCloseds MMClass) :=
    TopologicalSpace.NonemptyCloseds.wijsman MMClass
  rw [← isOpen_compl_iff]
  exact TopologicalSpace.NonemptyCloseds.wijsman_le_fell _
    isClosed_range_toCloseds_fell.isOpen_compl

/-- `DownwardFamily` is closed in `NonemptyCloseds MMClass` for both the ambient Fell and Wijsman
topologies. -/
theorem thm_downward_fell_closed :
    (@IsClosed (TopologicalSpace.NonemptyCloseds MMClass)
      (TopologicalSpace.NonemptyCloseds.fell MMClass) (Set.range DownwardFamily.toCloseds)) ∧
    (@IsClosed (TopologicalSpace.NonemptyCloseds MMClass)
      (TopologicalSpace.NonemptyCloseds.wijsman MMClass) (Set.range DownwardFamily.toCloseds)) :=
  ⟨isClosed_range_toCloseds_fell, isClosed_range_toCloseds_wijsman⟩

/-! ### Painlevé–Kuratowski Net Convergence and `tau_K` Subspace Topology -/

/-- The Painlevé–Kuratowski lower limit $\mathrm{Li}_{\lambda \in \Lambda} A_\lambda$ of a
net of subsets of `MMClass`. -/
def liNet {Λ : Type*} [Preorder Λ] (A : Λ → Set MMClass) : Set MMClass :=
  {X : MMClass | ∀ U ∈ 𝓝 X, ∃ i₀ : Λ, ∀ i : Λ, i₀ ≤ i → (A i ∩ U).Nonempty}

/-- Unfolding of `liNet`. -/
theorem liNet_def {Λ : Type*} [Preorder Λ] (A : Λ → Set MMClass) :
    liNet A = {X : MMClass | ∀ U ∈ 𝓝 X, ∃ i₀ : Λ, ∀ i : Λ, i₀ ≤ i → (A i ∩ U).Nonempty} := by
  rfl

/-- Membership characterization for `liNet`. -/
@[simp]
theorem mem_liNet {Λ : Type*} [Preorder Λ] {A : Λ → Set MMClass} {X : MMClass} :
    X ∈ liNet A ↔ ∀ U ∈ 𝓝 X, ∃ i₀ : Λ, ∀ i : Λ, i₀ ≤ i → (A i ∩ U).Nonempty := by
  rfl

/-- The Painlevé–Kuratowski upper limit $\mathrm{Ls}_{\lambda \in \Lambda} A_\lambda$ of a
net of subsets of `MMClass`. -/
def lsNet {Λ : Type*} [Preorder Λ] (A : Λ → Set MMClass) : Set MMClass :=
  {X : MMClass | ∀ U ∈ 𝓝 X, ∀ i₀ : Λ, ∃ i : Λ, i₀ ≤ i ∧ (A i ∩ U).Nonempty}

/-- Unfolding of `lsNet`. -/
theorem lsNet_def {Λ : Type*} [Preorder Λ] (A : Λ → Set MMClass) :
    lsNet A = {X : MMClass | ∀ U ∈ 𝓝 X, ∀ i₀ : Λ, ∃ i : Λ, i₀ ≤ i ∧ (A i ∩ U).Nonempty} := by
  rfl

/-- Membership characterization for `lsNet`. -/
@[simp]
theorem mem_lsNet {Λ : Type*} [Preorder Λ] {A : Λ → Set MMClass} {X : MMClass} :
    X ∈ lsNet A ↔ ∀ U ∈ 𝓝 X, ∀ i₀ : Λ, ∃ i : Λ, i₀ ≤ i ∧ (A i ∩ U).Nonempty := by
  rfl

/-- Painlevé–Kuratowski convergence of a net of closed subsets of `MMClass`:
`liNet A = A₀` and `lsNet A = A₀`. -/
def IsPKNetLimit {Λ : Type*} [Preorder Λ]
    (A : Λ → TopologicalSpace.Closeds MMClass) (A₀ : TopologicalSpace.Closeds MMClass) : Prop :=
  liNet (fun i ↦ (A i : Set MMClass)) = (A₀ : Set MMClass) ∧
    lsNet (fun i ↦ (A i : Set MMClass)) = (A₀ : Set MMClass)

/-- Definitional unfolding of `IsPKNetLimit`. -/
theorem isPKNetLimit_iff {Λ : Type*} [Preorder Λ]
    {A : Λ → TopologicalSpace.Closeds MMClass} {A₀ : TopologicalSpace.Closeds MMClass} :
    IsPKNetLimit A A₀ ↔
      liNet (fun i ↦ (A i : Set MMClass)) = (A₀ : Set MMClass) ∧
        lsNet (fun i ↦ (A i : Set MMClass)) = (A₀ : Set MMClass) := by
  rfl

/-- For directed nonempty preorders, `IsPKNetLimit` coincides with
`TopologicalSpace.Closeds.IsPainleveKuratowskiLimit atTop`. -/
theorem isPKNetLimit_iff_isPainleveKuratowskiLimit {Λ : Type*} [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    {A : Λ → TopologicalSpace.Closeds MMClass} {A₀ : TopologicalSpace.Closeds MMClass} :
    IsPKNetLimit A A₀ ↔ TopologicalSpace.Closeds.IsPainleveKuratowskiLimit atTop A A₀ := by
  rw [isPKNetLimit_iff, TopologicalSpace.Closeds.isPainleveKuratowskiLimit_iff,
    Set.ext_iff, Set.ext_iff]
  simp only [mem_liNet, mem_lsNet, Filter.eventually_atTop, Filter.frequently_atTop]
  constructor
  · rintro ⟨hli, hls⟩ X
    exact ⟨(hli X).symm, (hls X).symm⟩
  · intro h
    exact ⟨fun X ↦ (h X).1.symm, fun X ↦ (h X).2.symm⟩

private lemma isPainleveKuratowskiLimit_of_tendsto_wijsman {ι : Type*} {l : Filter ι}
    [l.NeBot] {F : ι → DownwardFamily} {A : DownwardFamily}
    (htend : @Tendsto ι (TopologicalSpace.NonemptyCloseds MMClass) (fun i ↦ (F i).toCloseds) l
      (@nhds _ (TopologicalSpace.NonemptyCloseds.wijsman MMClass) A.toCloseds)) :
    TopologicalSpace.Closeds.IsPainleveKuratowskiLimit l
      (fun i ↦ (F i).toCloseds.toCloseds) A.toCloseds.toCloseds := by
  rw [TopologicalSpace.NonemptyCloseds.tendsto_wijsman_iff] at htend
  intro X
  have hcoord : Tendsto (fun i ↦ boxInfDist X (F i : Set MMClass)) l
      (𝓝 (boxInfDist X (A : Set MMClass))) := by
    simpa [boxInfDist_def, DownwardFamily.coe_toCloseds] using htend X
  constructor
  · constructor
    · intro hXA U hUx
      obtain ⟨r, hr0, hr_sub⟩ := Metric.mem_nhds_iff.mp hUx
      have hXA0 : boxInfDist X (A : Set MMClass) = 0 := boxInfDist_zero_of_mem hXA
      have hev := (Metric.tendsto_nhds.mp hcoord) r hr0
      filter_upwards [hev] with i hi
      rw [hXA0, Real.dist_eq, sub_zero, abs_of_nonneg boxInfDist_nonneg, boxInfDist_def] at hi
      obtain ⟨Y, hYF, hXY⟩ := (Metric.infDist_lt_iff (F i).nonempty).mp hi
      exact ⟨Y, hYF, hr_sub (by simpa [Metric.mem_ball, dist_comm] using hXY)⟩
    · intro hhit
      by_contra hXA
      have hδ : 0 < boxInfDist X (A : Set MMClass) :=
        (A.isClosed.notMem_iff_infDist_pos A.nonempty).mp hXA
      have hev : ∀ᶠ i in l, boxInfDist X (A : Set MMClass) / 2 <
          boxInfDist X (F i : Set MMClass) := by
        filter_upwards [(Metric.tendsto_nhds.mp hcoord)
          (boxInfDist X (A : Set MMClass) / 2) (half_pos hδ)] with i hi
        rw [Real.dist_eq, abs_lt] at hi
        linarith
      have hev_hit := hhit (Metric.ball X (boxInfDist X (A : Set MMClass) / 2))
        (Metric.ball_mem_nhds X (half_pos hδ))
      obtain ⟨i, hi1, Y, hYF, hXY⟩ := (hev.and hev_hit).exists
      rw [Metric.mem_ball, dist_comm] at hXY
      have hYF' : Y ∈ (F i : Set MMClass) := hYF
      linarith [boxInfDist_le_dist_of_mem (X := X) hYF']
  · constructor
    · intro hXA U hUx
      obtain ⟨r, hr0, hr_sub⟩ := Metric.mem_nhds_iff.mp hUx
      have hXA0 : boxInfDist X (A : Set MMClass) = 0 := boxInfDist_zero_of_mem hXA
      have hev := (Metric.tendsto_nhds.mp hcoord) r hr0
      refine (hev.mono fun i hi ↦ ?_).frequently
      rw [hXA0, Real.dist_eq, sub_zero, abs_of_nonneg boxInfDist_nonneg, boxInfDist_def] at hi
      obtain ⟨Y, hYF, hXY⟩ := (Metric.infDist_lt_iff (F i).nonempty).mp hi
      exact ⟨Y, hYF, hr_sub (by simpa [Metric.mem_ball, dist_comm] using hXY)⟩
    · intro hfreq
      by_contra hXA
      have hδ : 0 < boxInfDist X (A : Set MMClass) :=
        (A.isClosed.notMem_iff_infDist_pos A.nonempty).mp hXA
      have hev : ∀ᶠ i in l, boxInfDist X (A : Set MMClass) / 2 <
          boxInfDist X (F i : Set MMClass) := by
        filter_upwards [(Metric.tendsto_nhds.mp hcoord)
          (boxInfDist X (A : Set MMClass) / 2) (half_pos hδ)] with i hi
        rw [Real.dist_eq, abs_lt] at hi
        linarith
      have hfreq_hit := hfreq (Metric.ball X (boxInfDist X (A : Set MMClass) / 2))
        (Metric.ball_mem_nhds X (half_pos hδ))
      obtain ⟨i, ⟨Y, hYF, hXY⟩, hi1⟩ := (hfreq_hit.and_eventually hev).exists
      rw [Metric.mem_ball, dist_comm] at hXY
      have hYF' : Y ∈ (F i : Set MMClass) := hYF
      linarith [boxInfDist_le_dist_of_mem (X := X) hYF']

/-- Four-way equivalence for nets in `DownwardFamily`: Painlevé–Kuratowski convergence, Fell
convergence, Wijsman convergence, and `dFin` convergence. -/
theorem cor_downward_kp {Λ : Type*} [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ]
    (A_net : Λ → DownwardFamily) (A : DownwardFamily) :
    List.TFAE [
      IsPKNetLimit (fun i ↦ (A_net i).toCloseds.toCloseds) A.toCloseds.toCloseds,
      @Tendsto Λ (TopologicalSpace.NonemptyCloseds MMClass) (fun i ↦ (A_net i).toCloseds)
        atTop (@nhds _ (TopologicalSpace.NonemptyCloseds.fell MMClass) A.toCloseds),
      @Tendsto Λ (TopologicalSpace.NonemptyCloseds MMClass) (fun i ↦ (A_net i).toCloseds)
        atTop (@nhds _ (TopologicalSpace.NonemptyCloseds.wijsman MMClass) A.toCloseds),
      Tendsto (fun i ↦ dFin (A_net i) A) atTop (𝓝 0)
    ] := by
  tfae_have 1 → 2 := by
    intro hPK
    rw [isPKNetLimit_iff_isPainleveKuratowskiLimit] at hPK
    have hfull := TopologicalSpace.Closeds.tendsto_fell_of_isPainleveKuratowskiLimit hPK
    let _ : TopologicalSpace (TopologicalSpace.Closeds MMClass) :=
      TopologicalSpace.Closeds.fell MMClass
    rw [TopologicalSpace.Closeds.fell_eq_induced_toCloseds, nhds_induced, tendsto_comap_iff]
    exact hfull
  tfae_have 2 ↔ 4 := by
    let _ : TopologicalSpace (TopologicalSpace.NonemptyCloseds MMClass) :=
      TopologicalSpace.NonemptyCloseds.fell MMClass
    rw [← tendsto_dFinTop_iff, ← relFellTop_eq_dFinTop, relFellTop_def, nhds_induced,
      tendsto_comap_iff]
    rfl
  tfae_have 3 ↔ 4 := by
    rw [← tendsto_dFinTop_iff, ← restrWijsmanTop_eq_dFinTop, tendsto_restrWijsmanTop_iff,
      TopologicalSpace.NonemptyCloseds.tendsto_wijsman_iff]
    simp only [boxInfDist_def, DownwardFamily.coe_toCloseds]
  tfae_have 3 → 1 := by
    intro hW
    rw [isPKNetLimit_iff_isPainleveKuratowskiLimit]
    exact isPainleveKuratowskiLimit_of_tendsto_wijsman hW
  tfae_finish

/-- `DownwardFamily` embeds as a closed subset of `(Closeds MMClass, tau_K)`. -/
theorem isClosed_range_toCloseds_tauK :
    @IsClosed (TopologicalSpace.Closeds MMClass)
      (TopologicalSpace.Closeds.painleveKuratowskiTopology MMClass)
      (Set.range fun A : DownwardFamily ↦ A.toCloseds.toCloseds) := by
  have hfull : @IsClosed (TopologicalSpace.Closeds MMClass)
      (TopologicalSpace.Closeds.fell MMClass)
      (Set.range fun A : DownwardFamily ↦ A.toCloseds.toCloseds) := by
    let _ : TopologicalSpace (TopologicalSpace.Closeds MMClass) :=
      TopologicalSpace.Closeds.fell MMClass
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro C hCn
    by_cases hCne : (C : Set MMClass).Nonempty
    · let C' : TopologicalSpace.NonemptyCloseds MMClass := ⟨C, hCne⟩
      have hC'n : C' ∉ Set.range DownwardFamily.toCloseds := by
        rintro ⟨A, hA⟩
        exact hCn ⟨A, congrArg TopologicalSpace.NonemptyCloseds.toCloseds hA⟩
      have hopen' : @IsOpen (TopologicalSpace.NonemptyCloseds MMClass)
          ((TopologicalSpace.Closeds.fell MMClass).induced
            TopologicalSpace.NonemptyCloseds.toCloseds)
          (Set.range DownwardFamily.toCloseds)ᶜ := by
        rw [← TopologicalSpace.Closeds.fell_eq_induced_toCloseds]
        exact isClosed_range_toCloseds_fell.isOpen_compl
      obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp hopen'
      let V : Set (TopologicalSpace.Closeds MMClass) :=
        O ∩ TopologicalSpace.Closeds.hit Set.univ
      have hV_open : IsOpen V :=
        hO_open.inter (TopologicalSpace.Closeds.isOpen_fell_hit isOpen_univ)
      have hCV : C ∈ V := by
        refine ⟨?_, ?_⟩
        · have : C' ∈ TopologicalSpace.NonemptyCloseds.toCloseds ⁻¹' O := hO_eq ▸ hC'n
          exact this
        · simpa [TopologicalSpace.Closeds.mem_hit] using hCne
      refine Filter.mem_of_superset (hV_open.mem_nhds hCV) ?_
      rintro D hDV ⟨A, rfl⟩
      have hA_mem : A.toCloseds ∈ TopologicalSpace.NonemptyCloseds.toCloseds ⁻¹' O := hDV.1
      rw [hO_eq] at hA_mem
      exact hA_mem ⟨A, rfl⟩
    · let K : Set MMClass := {MMClass.point}
      have hO_open : IsOpen (TopologicalSpace.Closeds.miss Kᶜ) :=
        TopologicalSpace.Closeds.isOpen_fell_miss_compl isCompact_singleton
      have hCO : C ∈ TopologicalSpace.Closeds.miss Kᶜ := by
        rw [TopologicalSpace.Closeds.mem_miss, Set.subset_compl_iff_disjoint_right,
          Set.disjoint_left]
        intro x hxC _
        exact hCne ⟨x, hxC⟩
      refine Filter.mem_of_superset (hO_open.mem_nhds hCO) ?_
      rintro D hDO ⟨A, rfl⟩
      rw [TopologicalSpace.Closeds.mem_miss, Set.subset_compl_iff_disjoint_right,
        Set.disjoint_left] at hDO
      exact hDO A.point_mem (Set.mem_singleton MMClass.point)
  let _ : TopologicalSpace (TopologicalSpace.Closeds MMClass) :=
    TopologicalSpace.Closeds.painleveKuratowskiTopology MMClass
  rw [← isOpen_compl_iff]
  exact TopologicalSpace.Closeds.painleveKuratowskiTopology_le_fell _ hfull.isOpen_compl

/-- The subspace topology on `DownwardFamily` induced by `Closeds.painleveKuratowskiTopology`
coincides with `relFellTop`. -/
theorem tauK_induced_eq_relFellTop :
    (TopologicalSpace.Closeds.painleveKuratowskiTopology MMClass).induced
      (fun A : DownwardFamily ↦ A.toCloseds.toCloseds) = relFellTop := by
  refine le_antisymm ?_ ?_
  · rw [relFellTop_eq_induced_closeds_fell]
    exact induced_mono TopologicalSpace.Closeds.painleveKuratowskiTopology_le_fell
  · rw [← @continuous_id_iff_le _ relFellTop _,
      @continuous_induced_rng _ _ _ _ _
        (TopologicalSpace.Closeds.painleveKuratowskiTopology MMClass) relFellTop,
      @continuous_iff_continuousAt DownwardFamily (TopologicalSpace.Closeds MMClass) relFellTop
        (TopologicalSpace.Closeds.painleveKuratowskiTopology MMClass) _]
    intro A
    let l : Filter DownwardFamily := @nhds _ relFellTop A
    have : l.NeBot := @nhds_neBot _ relFellTop A
    have htend_id : @Tendsto DownwardFamily DownwardFamily id l (@nhds _ relFellTop A) :=
      tendsto_id
    have htend_w : @Tendsto DownwardFamily (TopologicalSpace.NonemptyCloseds MMClass)
        (fun B ↦ B.toCloseds) l
        (@nhds _ (TopologicalSpace.NonemptyCloseds.wijsman MMClass) A.toCloseds) := by
      have htend_rw : @Tendsto DownwardFamily DownwardFamily id l (@nhds _ restrWijsmanTop A) := by
        rwa [← relFellTop_eq_restrWijsmanTop]
      let _ : TopologicalSpace (TopologicalSpace.NonemptyCloseds MMClass) :=
        TopologicalSpace.NonemptyCloseds.wijsman MMClass
      rw [restrWijsmanTop_def, nhds_induced, tendsto_comap_iff] at htend_rw
      exact htend_rw
    exact TopologicalSpace.Closeds.tendsto_painleveKuratowskiTopology_of_isPainleveKuratowskiLimit
      (isPainleveKuratowskiLimit_of_tendsto_wijsman htend_w)

/-! ### Associated Pyramids and Metric Completion -/

/-- Canonical embedding of `PullbackMMClass` into `PyramidDFin` via associated pyramids. -/
def associatedEmbedding : PullbackMMClass → PyramidDFin :=
  fun X ↦ ⟨Pyramid.associated X.toMMClass⟩

/-- Unfolding of `associatedEmbedding`. -/
theorem associatedEmbedding_def :
    associatedEmbedding = fun X : PullbackMMClass ↦ ⟨Pyramid.associated X.toMMClass⟩ := by
  rfl

/-- Evaluation of `associatedEmbedding`. -/
@[simp]
theorem associatedEmbedding_apply (X : PullbackMMClass) :
    associatedEmbedding X = ⟨Pyramid.associated X.toMMClass⟩ := by
  rfl

/-- `associatedEmbedding` is an isometry from `(PullbackMMClass, mmDFin)` into
`(PyramidDFin, dFin)`. -/
theorem isometry_associatedEmbedding : Isometry associatedEmbedding :=
  Isometry.of_dist_eq fun _ _ ↦ by simp [mmDFin_def]

/-- The metric topology on `PyramidDFin` coincides with the topology pulled back from
`Pyramid.weakTop` along `PyramidDFin.toPyramid`. -/
theorem topology_pyramidDFin_eq_weakTop :
    (inferInstance : TopologicalSpace PyramidDFin) =
      Pyramid.weakTop.induced PyramidDFin.toPyramid := by
  let t₂ : TopologicalSpace Pyramid := pyramidDFinMetricSpace.toUniformSpace.toTopologicalSpace
  have h12 : (inferInstance : TopologicalSpace PyramidDFin) = t₂.induced PyramidDFin.toPyramid := by
    refine le_antisymm ?_ ?_
    · rw [← @continuous_id_iff_le _ (inferInstance : TopologicalSpace PyramidDFin)
          (t₂.induced PyramidDFin.toPyramid),
        @continuous_induced_rng _ _ _ _ _ t₂ (inferInstance : TopologicalSpace PyramidDFin)]
      refine @Metric.continuous_iff PyramidDFin Pyramid
        PyramidDFin.instMetricSpace.toPseudoMetricSpace
        pyramidDFinMetricSpace.toPseudoMetricSpace PyramidDFin.toPyramid |>.mpr
          fun P ε hε ↦ ⟨ε, hε, fun Q hQ ↦ ?_⟩
      rwa [pyramidDFinMetricSpace_dist]
    · have hmk : @Continuous Pyramid PyramidDFin t₂ inferInstance PyramidDFin.mk := by
        refine @Metric.continuous_iff Pyramid PyramidDFin
          pyramidDFinMetricSpace.toPseudoMetricSpace
          PyramidDFin.instMetricSpace.toPseudoMetricSpace PyramidDFin.mk |>.mpr
            fun P ε hε ↦ ⟨ε, hε, fun Q hQ ↦ ?_⟩
        rw [PyramidDFin.dist_eq]
        change @dist Pyramid pyramidDFinMetricSpace.toDist Q P < ε at hQ
        rwa [pyramidDFinMetricSpace_dist] at hQ
      intro s hs
      exact (@isOpen_induced_iff PyramidDFin Pyramid (t := t₂) (f := PyramidDFin.toPyramid)
        (s := s)).mpr ⟨PyramidDFin.mk ⁻¹' s, hmk.isOpen_preimage s hs, rfl⟩
  dsimp only [t₂] at h12
  rw [h12, pyramidDFinMetricSpace_top_eq_weakTop]

private def pyramidHomeomorphPyramidDFin : Pyramid ≃ₜ PyramidDFin where
  toFun := PyramidDFin.mk
  invFun := PyramidDFin.toPyramid
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    change @Continuous Pyramid PyramidDFin Pyramid.weakTop inferInstance PyramidDFin.mk
    rw [@continuous_def Pyramid PyramidDFin Pyramid.weakTop inferInstance PyramidDFin.mk]
    intro s hs
    rw [topology_pyramidDFin_eq_weakTop] at hs
    obtain ⟨u, hu, rfl⟩ := isOpen_induced_iff.mp hs
    exact hu
  continuous_invFun := by
    change @Continuous PyramidDFin Pyramid inferInstance Pyramid.weakTop PyramidDFin.toPyramid
    rw [@continuous_def PyramidDFin Pyramid inferInstance Pyramid.weakTop PyramidDFin.toPyramid]
    intro u hu
    rw [topology_pyramidDFin_eq_weakTop]
    exact isOpen_induced_iff.mpr ⟨u, hu, rfl⟩

/-- `associatedEmbedding` has dense range in `PyramidDFin`. -/
theorem denseRange_associatedEmbedding : DenseRange associatedEmbedding := by
  have hrange : Set.range associatedEmbedding =
      pyramidHomeomorphPyramidDFin '' Set.range Pyramid.associated := by
    ext P
    constructor
    · rintro ⟨X, rfl⟩
      exact ⟨Pyramid.associated X.toMMClass, ⟨X.toMMClass, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨X, rfl⟩, rfl⟩
      exact ⟨⟨X⟩, rfl⟩
  rw [DenseRange, dense_iff_closure_eq, hrange, ← pyramidHomeomorphPyramidDFin.image_closure,
    Pyramid.denseRange_associated.closure_range, Set.image_univ,
    pyramidHomeomorphPyramidDFin.surjective.range_eq]

/-- `PyramidDFin` is compact. -/
theorem compactSpace_pyramidDFin : CompactSpace PyramidDFin :=
  pyramidHomeomorphPyramidDFin.compactSpace

/-- `PyramidDFin` is complete. -/
theorem completeSpace_pyramidDFin : CompleteSpace PyramidDFin := by
  have : CompactSpace PyramidDFin := compactSpace_pyramidDFin
  exact completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete

/-- Associated pyramids embed `PullbackMMClass` isometrically with dense range into the compact
complete metric space `PyramidDFin`, making `PyramidDFin` its metric completion. -/
theorem prop_associated_completion :
    Isometry associatedEmbedding ∧ Topology.IsEmbedding associatedEmbedding ∧
      DenseRange associatedEmbedding ∧ CompleteSpace PyramidDFin ∧ CompactSpace PyramidDFin :=
  ⟨isometry_associatedEmbedding, isometry_associatedEmbedding.isEmbedding,
    denseRange_associatedEmbedding, completeSpace_pyramidDFin, compactSpace_pyramidDFin⟩

/-- Introductory completion proposition: `associatedEmbedding` is an isometric dense embedding
into the compact complete space `PyramidDFin`. -/
theorem prop_intro_associated_completion :
    Isometry associatedEmbedding ∧ Topology.IsEmbedding associatedEmbedding ∧
      DenseRange associatedEmbedding ∧ CompleteSpace PyramidDFin ∧ CompactSpace PyramidDFin :=
  prop_associated_completion

/-! ### Non-Vacuity Sanity Check -/

/-- Proper containment of `DownwardFamily` inside `NonemptyCloseds MMClass`: there exists a
nonempty closed subset of `MMClass` that is not downward closed. -/
theorem exists_nonemptyClosed_not_downward :
    ∃ C : TopologicalSpace.NonemptyCloseds MMClass, C ∉ Set.range DownwardFamily.toCloseds := by
  have hne : ∃ X : MMClass, X ≠ MMClass.point := by
    by_contra hall
    push Not at hall
    obtain ⟨A, B, hpos⟩ := exists_nondegenerate_dFin_pos
    have hAB : A = B := DownwardFamily.ext (Set.ext fun X ↦ by
      rw [hall X]
      exact ⟨fun _ ↦ B.point_mem, fun _ ↦ A.point_mem⟩)
    rw [hAB, dFin_self] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨X, hX⟩ := hne
  refine ⟨TopologicalSpace.NonemptyCloseds.singleton X, ?_⟩
  rintro ⟨A, hA⟩
  have hpt : MMClass.point ∈ (TopologicalSpace.NonemptyCloseds.singleton X : Set MMClass) := by
    rw [← hA, DownwardFamily.coe_toCloseds]
    exact A.point_mem
  rw [TopologicalSpace.NonemptyCloseds.coe_singleton, Set.mem_singleton_iff] at hpt
  exact hX hpt.symm

end Papers.arxiv_2610_27795

end
