module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Björn and Jana Björn,
   "Quasicontinuity of N^{1,\infty} functions and the Vitali-Carathéodory property on general
   metric spaces", arXiv:2605.22674 (v1), https://arxiv.org/abs/2605.22674v1. Original paper
   copyright (c) 2026 Anders Björn and Jana Björn, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Connected Components, Local Connectedness, and the Harmonic Comb Metric Measure Space

This module formalizes the general-topology characterizations of open connected components and
local connectedness from Section 4 of Anders Björn and Jana Björn, *"Quasicontinuity of
$N^{1,\infty}$ functions and the Vitali–Carathéodory property on general metric spaces"*
(`arXiv:2605.22674v1`), together with the compact connected harmonic comb metric measure space.

## Main declarations

* `Papers.arxiv_2605_22674.locallyConnectedSpace_iff_ball_connected_nhds`: metric-ball neighborhood
  characterization of local connectedness.
* `Papers.arxiv_2605_22674.forall_isOpen_connectedComponent_iff_notMem_closure_compl`: every
  connected component of `X` is open if and only if no point lies in the closure of the complement
  of its own connected component (`∀ x, x ∉ closure (connectedComponent x)ᶜ`).
* `Papers.arxiv_2605_22674.locallyConnectedSpace_iff_forall_isOpen_connectedComponentIn`: `X` is
  locally connected if and only if for every open set `U ⊆ X` and `x ∈ U`,
  `connectedComponentIn U x` is open.
* `Papers.arxiv_2605_22674.not_exists_mem_nhds_isConnected_of_mem_closure_compl_connectedComponent`:
  if `x ∈ closure (connectedComponent x)ᶜ`, then `x` admits no connected neighborhood.
* `Papers.arxiv_2605_22674.not_locallyConnectedSpace_of_mem_closure_compl_connectedComponent`: if
  some point lies in `closure (connectedComponent x)ᶜ`, then `X` is not locally connected.
* `Papers.arxiv_2605_22674.harmonicCombSet` and `Papers.arxiv_2605_22674.HarmonicComb`: the
  compact connected harmonic comb in `ℝ × ℝ`, formed by `[0, 1] × {0}`, `{0} × [0, 1]`, and
  `{(1 / 2) ^ (n + 1)} × [0, 1]` for `n : ℕ`.
* `Papers.arxiv_2605_22674.harmonicComb_isOpen_connectedComponent` and
  `Papers.arxiv_2605_22674.not_locallyConnectedSpace_harmonicComb`: every global connected component
  of `HarmonicComb` is open, yet `HarmonicComb` is not locally connected.
* `Papers.arxiv_2605_22674.harmonicCombBorelMeasure` and
  `Papers.arxiv_2605_22674.harmonicCombMeasure`: the complete finite Borel outer-regular
  open-positive measure on `HarmonicComb`, together with
  `Papers.arxiv_2605_22674.harmonicComb_measure_ball_pos_and_lt_top` verifying `0 < μ(B) < ⊤` on
  every metric ball.

## Source correspondence

* Standing metric-measure assumptions (`noteLinfty.tex`, Section 1, lines 455–459): instantiated
  on `Papers.arxiv_2605_22674.HarmonicComb` and `Papers.arxiv_2605_22674.harmonicCombMeasure` via
  `OpensMeasurableSpace`, `Measure.IsComplete`, `Measure.OuterRegular`, `Measure.IsOpenPosMeasure`,
  `IsFiniteMeasure`, `Papers.arxiv_2605_22674.exists_borel_superset_measure_eq`, and
  `Papers.arxiv_2605_22674.harmonicComb_measure_ball_pos_and_lt_top`.
* Definition 4.1 (`\label{deff-lc}`, lines 824–831):
  `Papers.arxiv_2605_22674.locallyConnectedSpace_iff_ball_connected_nhds`.
* Section 4 component remarks (lines 833–836) and Remark 4.3(a)–(b) (lines 867–889):
  `Papers.arxiv_2605_22674.forall_isOpen_connectedComponent_iff_notMem_closure_compl`,
  `Papers.arxiv_2605_22674.locallyConnectedSpace_iff_forall_isOpen_connectedComponentIn`,
  `Papers.arxiv_2605_22674.not_exists_mem_nhds_isConnected_of_mem_closure_compl_connectedComponent`,
  and `Papers.arxiv_2605_22674.not_locallyConnectedSpace_of_mem_closure_compl_connectedComponent`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2605_22674

/-! ### General-topology characterizations of open components and local connectedness -/

section GeneralTopology

/-- In a pseudometric space, local connectedness is equivalent to the existence, for every point
`x` and radius `r > 0`, of a (not necessarily open) connected neighborhood `G` of `x` contained in
`Metric.ball x r`. -/
theorem locallyConnectedSpace_iff_ball_connected_nhds {X : Type*} [PseudoMetricSpace X] :
    LocallyConnectedSpace X ↔
      ∀ (x : X) {r : ℝ}, 0 < r → ∃ G ∈ 𝓝 x, G ⊆ Metric.ball x r ∧ IsConnected G := by
  constructor
  · intro _ x r hr
    obtain ⟨V, hVB, hVo, hxV, hVc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x (Metric.ball x r)
        (Metric.ball_mem_nhds x hr)
    exact ⟨V, hVo.mem_nhds hxV, hVB, hVc⟩
  · intro h
    rw [locallyConnectedSpace_iff_connected_subsets]
    intro x U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨G, hG, hGB, hGc⟩ := h x hr
    exact ⟨G, hG, hGc.isPreconnected, hGB.trans hrU⟩

/-- Every connected component of a topological space `X` is open if and only if no point `x : X`
belongs to the closure of the complement of its connected component. -/
theorem forall_isOpen_connectedComponent_iff_notMem_closure_compl
    {X : Type*} [TopologicalSpace X] :
    (∀ x : X, IsOpen (connectedComponent x)) ↔
      ∀ x : X, x ∉ closure (connectedComponent x)ᶜ := by
  constructor
  · intro h x hx
    rw [(h x).isClosed_compl.closure_eq] at hx
    exact hx mem_connectedComponent
  · intro h x
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hy_notMem : y ∉ closure (connectedComponent x)ᶜ := by
      rw [connectedComponent_eq hy]
      exact h y
    refine Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hy_notMem) ?_
    intro z hz
    by_contra hz_notMem
    exact hz (subset_closure hz_notMem)

/-- A topological space `X` is locally connected if and only if for every open set `U ⊆ X` and
every `x ∈ U`, the connected component `connectedComponentIn U x` of `x` in `U` is open. -/
theorem locallyConnectedSpace_iff_forall_isOpen_connectedComponentIn
    {X : Type*} [TopologicalSpace X] :
    LocallyConnectedSpace X ↔
      ∀ U : Set X, IsOpen U → ∀ x ∈ U, IsOpen (connectedComponentIn U x) :=
  locallyConnectedSpace_iff_connectedComponentIn_open

/-- If `x` belongs to the closure of the complement of its connected component, then `x` has no
connected neighborhood. -/
theorem not_exists_mem_nhds_isConnected_of_mem_closure_compl_connectedComponent
    {X : Type*} [TopologicalSpace X] {x : X}
    (hx : x ∈ closure (connectedComponent x)ᶜ) :
    ¬ ∃ G ∈ 𝓝 x, IsConnected G := by
  rintro ⟨G, hG_nhds, hG_conn⟩
  obtain ⟨y, hyG, hy_compl⟩ := mem_closure_iff_nhds.mp hx G hG_nhds
  exact hy_compl (hG_conn.isPreconnected.subset_connectedComponent (mem_of_mem_nhds hG_nhds) hyG)

/-- If some point `x` belongs to the closure of the complement of its connected component, then
the ambient space is not locally connected. -/
theorem not_locallyConnectedSpace_of_mem_closure_compl_connectedComponent
    {X : Type*} [TopologicalSpace X] {x : X}
    (hx : x ∈ closure (connectedComponent x)ᶜ) :
    ¬ LocallyConnectedSpace X := by
  intro h_lc
  obtain ⟨V, -, hVo, hxV, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp h_lc x univ univ_mem
  exact not_exists_mem_nhds_isConnected_of_mem_closure_compl_connectedComponent hx
    ⟨V, hVo.mem_nhds hxV, hVc⟩

end GeneralTopology

/-! ### The compact connected harmonic comb topological and metric space -/

/-- Underlying subset of `ℝ × ℝ` forming the compact connected harmonic comb: the horizontal base
`[0, 1] × {0}`, the vertical limit tooth `{0} × [0, 1]`, and the vertical teeth
`{(1 / 2) ^ (n + 1)} × [0, 1]` for `n : ℕ`. -/
def harmonicCombSet : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 1 ∧ p.2 = 0} ∪
    {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Set.Icc 0 1} ∪
    ⋃ n : ℕ, {p : ℝ × ℝ | p.1 = (1 / 2 : ℝ) ^ (n + 1) ∧ p.2 ∈ Set.Icc 0 1}

/-- Unfolding identity for `harmonicCombSet`. -/
theorem harmonicCombSet_def :
    harmonicCombSet =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 1 ∧ p.2 = 0} ∪
        {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Set.Icc 0 1} ∪
        ⋃ n : ℕ, {p : ℝ × ℝ | p.1 = (1 / 2 : ℝ) ^ (n + 1) ∧ p.2 ∈ Set.Icc 0 1} :=
  rfl

@[simp, grind =]
theorem mem_harmonicCombSet_iff {p : ℝ × ℝ} :
    p ∈ harmonicCombSet ↔
      (p.1 ∈ Set.Icc 0 1 ∧ p.2 = 0) ∨
        (p.1 = 0 ∧ p.2 ∈ Set.Icc 0 1) ∨
        ∃ n : ℕ, p.1 = (1 / 2 : ℝ) ^ (n + 1) ∧ p.2 ∈ Set.Icc 0 1 := by
  simp [harmonicCombSet, or_assoc]

private lemma tendsto_half_pow_succ :
    Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

private lemma half_pow_succ_mem_Icc (n : ℕ) : (1 / 2 : ℝ) ^ (n + 1) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩

private lemma harmonicCombSet_eq_union_prod :
    harmonicCombSet =
      Set.Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ∪
        insert (0 : ℝ) (Set.range fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext ⟨x, y⟩
  simp only [mem_harmonicCombSet_iff, mem_union, mem_prod, mem_singleton_iff, mem_insert_iff,
    mem_range]
  grind

/-- `harmonicCombSet` is compact in `ℝ × ℝ`. -/
theorem isCompact_harmonicCombSet : IsCompact harmonicCombSet := by
  rw [harmonicCombSet_eq_union_prod]
  exact (isCompact_Icc.prod isCompact_singleton).union
    (tendsto_half_pow_succ.isCompact_insert_range.prod isCompact_Icc)

/-- `harmonicCombSet` is closed in `ℝ × ℝ`. -/
theorem isClosed_harmonicCombSet : IsClosed harmonicCombSet :=
  isCompact_harmonicCombSet.isClosed

/-- `harmonicCombSet` is bounded in `ℝ × ℝ`. -/
theorem isBounded_harmonicCombSet : Bornology.IsBounded harmonicCombSet :=
  isCompact_harmonicCombSet.isBounded

/-- `harmonicCombSet` is preconnected in `ℝ × ℝ`. -/
theorem isPreconnected_harmonicCombSet : IsPreconnected harmonicCombSet := by
  let xCoord : Option ℕ → ℝ
    | none => 0
    | some n => (1 / 2 : ℝ) ^ (n + 1)
  have hxCoord : ∀ i : Option ℕ, xCoord i ∈ Set.Icc (0 : ℝ) 1 := by
    rintro (_ | n)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact half_pow_succ_mem_Icc n
  let piece : Option ℕ → Set (ℝ × ℝ) := fun i ↦
    Set.Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ∪ {xCoord i} ×ˢ Set.Icc (0 : ℝ) 1
  have h_eq : harmonicCombSet = ⋃ i : Option ℕ, piece i := by
    ext ⟨x, y⟩
    simp only [mem_harmonicCombSet_iff, mem_iUnion, piece, Option.exists, xCoord, mem_union,
      mem_prod, mem_singleton_iff]
    constructor
    · rintro (h | h | ⟨n, hn⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨n, Or.inr hn⟩
    · rintro ((h | h) | ⟨n, h | h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨n, h⟩)
  rw [h_eq]
  refine isPreconnected_iUnion ⟨(0, 0), mem_iInter.mpr fun _ ↦ Or.inl ⟨⟨le_rfl, zero_le_one⟩, rfl⟩⟩
    fun i ↦ ?_
  exact IsPreconnected.union (xCoord i, 0) ⟨hxCoord i, rfl⟩ ⟨rfl, ⟨le_rfl, zero_le_one⟩⟩
    (isPreconnected_Icc.prod isPreconnected_singleton)
    (isPreconnected_singleton.prod isPreconnected_Icc)

/-- `harmonicCombSet` is connected in `ℝ × ℝ`. -/
theorem isConnected_harmonicCombSet : IsConnected harmonicCombSet :=
  ⟨⟨(0, 0), by simp⟩, isPreconnected_harmonicCombSet⟩

/-- The compact connected harmonic comb metric space, consisting of points in `ℝ × ℝ` belonging to
`harmonicCombSet`. -/
@[ext]
structure HarmonicComb where
  /-- Underlying point in `ℝ × ℝ`. -/
  val : ℝ × ℝ
  /-- Proof that `val` belongs to `harmonicCombSet`. -/
  property : val ∈ harmonicCombSet

/-- `HarmonicComb.val` is injective. -/
theorem HarmonicComb.val_injective : Function.Injective HarmonicComb.val :=
  fun _ _ ↦ HarmonicComb.ext

/-- Metric space structure on `HarmonicComb` induced by `HarmonicComb.val`. -/
instance instMetricSpaceHarmonicComb : MetricSpace HarmonicComb :=
  MetricSpace.induced HarmonicComb.val HarmonicComb.val_injective inferInstance

/-- Distance in `HarmonicComb` equals Euclidean `ℝ × ℝ` distance on underlying coordinates. -/
theorem HarmonicComb.dist_eq (p q : HarmonicComb) : dist p q = dist p.val q.val :=
  rfl

/-- `HarmonicComb.val` is an isometric embedding into `ℝ × ℝ`. -/
theorem HarmonicComb.isometry_val : Isometry HarmonicComb.val :=
  fun _ _ ↦ rfl

/-- `HarmonicComb.val` is a topological inducing map into `ℝ × ℝ`. -/
theorem HarmonicComb.isInducing_val : Topology.IsInducing HarmonicComb.val :=
  HarmonicComb.isometry_val.isUniformInducing.isInducing

/-- `HarmonicComb.val` is continuous. -/
@[continuity, fun_prop]
theorem HarmonicComb.continuous_val : Continuous HarmonicComb.val :=
  HarmonicComb.isometry_val.continuous

/-- Canonical homeomorphism between `HarmonicComb` and the subtype `↥harmonicCombSet`. -/
def harmonicCombHomeomorphSubtype : HarmonicComb ≃ₜ harmonicCombSet where
  toFun p := ⟨p.val, p.property⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl
  continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.mpr HarmonicComb.continuous_val
  continuous_invFun := HarmonicComb.isInducing_val.continuous_iff.mpr continuous_subtype_val

@[simp, grind =]
theorem harmonicCombHomeomorphSubtype_apply_coe (p : HarmonicComb) :
    (harmonicCombHomeomorphSubtype p : ℝ × ℝ) = p.val :=
  rfl

@[simp, grind =]
theorem harmonicCombHomeomorphSubtype_symm_apply_val (p : harmonicCombSet) :
    (harmonicCombHomeomorphSubtype.symm p).val = p.1 :=
  rfl

/-- `HarmonicComb` is nonempty, witnessed by the origin `(0, 0)`. -/
instance instNonemptyHarmonicComb : Nonempty HarmonicComb :=
  ⟨⟨(0, 0), by simp⟩⟩

/-- `HarmonicComb` is a compact metric space. -/
instance instCompactSpaceHarmonicComb : CompactSpace HarmonicComb := by
  have : CompactSpace harmonicCombSet := isCompact_iff_compactSpace.mp isCompact_harmonicCombSet
  exact harmonicCombHomeomorphSubtype.symm.compactSpace

/-- `HarmonicComb` is a connected topological space. -/
instance instConnectedSpaceHarmonicComb : ConnectedSpace HarmonicComb :=
  harmonicCombHomeomorphSubtype.connectedSpace_iff.mpr
    (Subtype.connectedSpace isConnected_harmonicCombSet)

/-- Every global connected component of `HarmonicComb` is open (in fact equal to `Set.univ`). -/
theorem harmonicComb_isOpen_connectedComponent (x : HarmonicComb) :
    IsOpen (connectedComponent x) := by
  simp

/-- `HarmonicComb` is not locally connected: points `(0, y)` with `y > 0` on the limit tooth admit
no small connected neighborhoods because nearby teeth accumulate on `{0} × [0, 1]`. -/
theorem not_locallyConnectedSpace_harmonicComb : ¬ LocallyConnectedSpace HarmonicComb := by
  intro h_lc
  let p₀ : HarmonicComb := ⟨(0, 1), by simp⟩
  let U : Set HarmonicComb := {q : HarmonicComb | (1 / 2 : ℝ) < q.val.2}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (continuous_snd.comp HarmonicComb.continuous_val)
  have hp₀U : p₀ ∈ U := by
    change (1 / 2 : ℝ) < (1 : ℝ)
    norm_num
  obtain ⟨V, hVU, hV_open, hp₀V, hV_conn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp h_lc p₀ U (hU_open.mem_nhds hp₀U)
  let toothTop : ℕ → HarmonicComb := fun n ↦
    ⟨((1 / 2 : ℝ) ^ (n + 1), 1), by simp [zero_le_one]⟩
  have h_tendsto_top : Tendsto toothTop atTop (𝓝 p₀) := by
    rw [HarmonicComb.isInducing_val.tendsto_nhds_iff]
    exact tendsto_half_pow_succ.prodMk_nhds tendsto_const_nhds
  obtain ⟨n, hnV⟩ := (h_tendsto_top.eventually (hV_open.mem_nhds hp₀V)).exists
  let S : Set ℝ := (fun q : HarmonicComb ↦ q.val.1) '' V
  have hS_preconn : IsPreconnected S :=
    hV_conn.isPreconnected.image _ (continuous_fst.comp HarmonicComb.continuous_val).continuousOn
  have hS_ord : S.OrdConnected := isPreconnected_iff_ordConnected.mp hS_preconn
  have h0S : (0 : ℝ) ∈ S := ⟨p₀, hp₀V, rfl⟩
  have hnS : (1 / 2 : ℝ) ^ (n + 1) ∈ S := ⟨toothTop n, hnV, rfl⟩
  set a : ℝ := (1 / 2 : ℝ) ^ (n + 1) with ha_def
  have ha_pos : 0 < a := by positivity
  set c : ℝ := 3 / 4 * a with hc_def
  have hc_mem : c ∈ Set.Icc (0 : ℝ) a := ⟨by positivity, by linarith⟩
  obtain ⟨q, hqV, hq_eq⟩ := hS_ord.out h0S hnS hc_mem
  have hq_y_pos : (1 / 2 : ℝ) < q.val.2 := hVU hqV
  have hq_y_ne : q.val.2 ≠ 0 := by linarith
  rcases mem_harmonicCombSet_iff.mp q.property with ⟨_, hy0⟩ | ⟨hx0, _⟩ | ⟨k, hxk, _⟩
  · exact hq_y_ne hy0
  · have hc_pos : 0 < c := by positivity
    linarith [hq_eq.symm.trans hx0]
  · have hc_eq : c = (1 / 2 : ℝ) ^ (k + 1) := hq_eq.symm.trans hxk
    rcases le_or_gt k n with hkn | hnk
    · have h_le : a ≤ (1 / 2 : ℝ) ^ (k + 1) := by
        rw [ha_def]
        exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ hkn)
      linarith
    · have h_le : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (n + 2) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ hnk)
      have h_pow : (1 / 2 : ℝ) ^ (n + 2) = 1 / 2 * a := by
        rw [ha_def]
        ring
      linarith

/-- There exists an open subset `U` of `HarmonicComb` and a point `x ∈ U` whose relative connected
component `connectedComponentIn U x` is not open, even though every global connected component of
`HarmonicComb` is open. -/
theorem exists_isOpen_not_isOpen_connectedComponentIn_harmonicComb :
    ∃ U : Set HarmonicComb, IsOpen U ∧ ∃ x ∈ U, ¬ IsOpen (connectedComponentIn U x) := by
  by_contra! h
  exact not_locallyConnectedSpace_harmonicComb
    (locallyConnectedSpace_iff_forall_isOpen_connectedComponentIn.mpr h)

/-! ### Complete Borel measure on `HarmonicComb` satisfying all standing assumptions -/

/-- Continuous parametrization of the horizontal base `[0, 1] × {0}` of `HarmonicComb`, clamped
outside `[0, 1]`. -/
noncomputable def harmonicCombBaseSeg (t : ℝ) : HarmonicComb :=
  ⟨(max 0 (min 1 t), 0),
    mem_harmonicCombSet_iff.mpr (Or.inl ⟨⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩,
      rfl⟩)⟩

/-- Continuous parametrization of the vertical limit segment `{0} × [0, 1]` of `HarmonicComb`,
clamped outside `[0, 1]`. -/
noncomputable def harmonicCombLimitSeg (t : ℝ) : HarmonicComb :=
  ⟨(0, max 0 (min 1 t)),
    mem_harmonicCombSet_iff.mpr
      (Or.inr (Or.inl ⟨rfl, ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩⟩))⟩

/-- Continuous parametrization of the `n`-th vertical tooth `{(1 / 2) ^ (n + 1)} × [0, 1]` of
`HarmonicComb`, clamped outside `[0, 1]`. -/
noncomputable def harmonicCombToothSeg (n : ℕ) (t : ℝ) : HarmonicComb :=
  ⟨((1 / 2 : ℝ) ^ (n + 1), max 0 (min 1 t)),
    mem_harmonicCombSet_iff.mpr
      (Or.inr (Or.inr ⟨n, rfl, ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩⟩))⟩

@[simp, grind =]
theorem harmonicCombBaseSeg_val (t : ℝ) :
    (harmonicCombBaseSeg t).val = (max 0 (min 1 t), 0) :=
  rfl

@[simp, grind =]
theorem harmonicCombLimitSeg_val (t : ℝ) :
    (harmonicCombLimitSeg t).val = (0, max 0 (min 1 t)) :=
  rfl

@[simp, grind =]
theorem harmonicCombToothSeg_val (n : ℕ) (t : ℝ) :
    (harmonicCombToothSeg n t).val = ((1 / 2 : ℝ) ^ (n + 1), max 0 (min 1 t)) :=
  rfl

private lemma max_zero_min_one_eq_of_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    max 0 (min 1 t) = t := by
  simp [min_eq_right ht.2, max_eq_right ht.1]

/-- `harmonicCombBaseSeg` is continuous. -/
@[continuity, fun_prop]
theorem continuous_harmonicCombBaseSeg : Continuous harmonicCombBaseSeg := by
  rw [HarmonicComb.isInducing_val.continuous_iff]
  change Continuous fun t : ℝ ↦ (max 0 (min 1 t), (0 : ℝ))
  fun_prop

/-- `harmonicCombLimitSeg` is continuous. -/
@[continuity, fun_prop]
theorem continuous_harmonicCombLimitSeg : Continuous harmonicCombLimitSeg := by
  rw [HarmonicComb.isInducing_val.continuous_iff]
  change Continuous fun t : ℝ ↦ ((0 : ℝ), max 0 (min 1 t))
  fun_prop

/-- `harmonicCombToothSeg n` is continuous. -/
@[continuity, fun_prop]
theorem continuous_harmonicCombToothSeg (n : ℕ) : Continuous (harmonicCombToothSeg n) := by
  rw [HarmonicComb.isInducing_val.continuous_iff]
  change Continuous fun t : ℝ ↦ ((1 / 2 : ℝ) ^ (n + 1), max 0 (min 1 t))
  fun_prop

private lemma restrict_Icc_pos_of_isOpen_of_mem {W : Set ℝ} (hW : IsOpen W) {t₀ : ℝ}
    (ht₀W : t₀ ∈ W) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    0 < (volume.restrict (Set.Icc (0 : ℝ) 1)) W := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW t₀ ht₀W
  rw [Real.ball_eq_Ioo] at hball
  let a : ℝ := max 0 (t₀ - δ / 2)
  let b : ℝ := min 1 (t₀ + δ / 2)
  have hab : a < b := by
    rcases ht₀ with ⟨ht₀0, ht₀1⟩
    exact max_lt (lt_min zero_lt_one (by linarith)) (lt_min (by linarith) (by linarith))
  have hsub : Set.Ioo a b ⊆ W ∩ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rcases hx with ⟨hax, hxb⟩
    have ha0 : 0 ≤ a := le_max_left _ _
    have hat : t₀ - δ / 2 ≤ a := le_max_right _ _
    have hb1 : b ≤ 1 := min_le_left _ _
    have hbt : b ≤ t₀ + δ / 2 := min_le_right _ _
    exact ⟨hball ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hpos : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  rw [Measure.restrict_apply hW.measurableSet]
  exact hpos.trans_le (measure_mono hsub)

section BorelConstruction

/-- Auxiliary Borel measurable space used locally during pre-completion measure construction. -/
local instance instBorelMeasurableSpaceAux : MeasurableSpace HarmonicComb :=
  borel HarmonicComb

/-- Auxiliary `BorelSpace` witness for `instBorelMeasurableSpaceAux`. -/
local instance instBorelSpaceAux : BorelSpace HarmonicComb :=
  ⟨rfl⟩

/-- Finite Borel measure on `(HarmonicComb, borel HarmonicComb)` defined as the sum of 1D Lebesgue
measure pushed forward to the base `[0, 1] × {0}`, the limit segment `{0} × [0, 1}`, and the
teeth `{(1 / 2) ^ (n + 1)} × [0, 1]` weighted by `(1 / 2) ^ (n + 1)`. -/
noncomputable def harmonicCombBorelMeasure : @Measure HarmonicComb (borel HarmonicComb) :=
  let μIcc : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  Measure.map harmonicCombBaseSeg μIcc +
    Measure.map harmonicCombLimitSeg μIcc +
    Measure.sum fun n : ℕ ↦ ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.map (harmonicCombToothSeg n) μIcc

private lemma harmonicCombBorelMeasure_univ :
    harmonicCombBorelMeasure Set.univ = 3 := by
  let μIcc : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμIcc : μIcc Set.univ = 1 := by
    simp [μIcc, Real.volume_Icc]
  have hbase : (Measure.map harmonicCombBaseSeg μIcc) Set.univ = 1 := by
    rw [Measure.map_apply continuous_harmonicCombBaseSeg.measurable MeasurableSet.univ,
      preimage_univ, hμIcc]
  have hlim : (Measure.map harmonicCombLimitSeg μIcc) Set.univ = 1 := by
    rw [Measure.map_apply continuous_harmonicCombLimitSeg.measurable MeasurableSet.univ,
      preimage_univ, hμIcc]
  have htooth : ∀ n : ℕ,
      (((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.map (harmonicCombToothSeg n) μIcc) Set.univ =
        (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
    intro n
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (continuous_harmonicCombToothSeg n).measurable MeasurableSet.univ,
      preimage_univ, hμIcc, mul_one]
  have hsum : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) = 1 := by
    have h1 : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) =
        (1 / 2 : ℝ≥0∞) * ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n := by
      simp_rw [pow_succ', ENNReal.tsum_mul_left]
    have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
      nth_rw 1 [← ENNReal.add_halves 1]
      exact ENNReal.add_sub_cancel_right (by simp)
    rw [h1, ENNReal.tsum_geometric, hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]
  change (Measure.map harmonicCombBaseSeg μIcc + Measure.map harmonicCombLimitSeg μIcc +
    Measure.sum fun n : ℕ ↦
      ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.map (harmonicCombToothSeg n) μIcc) Set.univ = 3
  rw [add_apply, add_apply, Measure.sum_apply _ MeasurableSet.univ, hbase, hlim]
  simp_rw [htooth]
  rw [hsum]
  norm_num

private lemma harmonicCombBorelMeasure_isFinite :
    @IsFiniteMeasure HarmonicComb (borel HarmonicComb) harmonicCombBorelMeasure :=
  ⟨by rw [harmonicCombBorelMeasure_univ]; exact ENNReal.coe_lt_top⟩

private lemma harmonicCombBorelMeasure_outerRegular :
    @Measure.OuterRegular HarmonicComb (borel HarmonicComb) _ harmonicCombBorelMeasure := by
  have : IsFiniteMeasure harmonicCombBorelMeasure := harmonicCombBorelMeasure_isFinite
  infer_instance

private lemma harmonicCombBorelMeasure_open_pos (U : Set HarmonicComb) (hU : IsOpen U)
    (hne : U.Nonempty) : harmonicCombBorelMeasure U ≠ 0 := by
  obtain ⟨q, hqU⟩ := hne
  let μIcc : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let toothMeas : ℕ → Measure HarmonicComb := fun k ↦
    ((1 / 2 : ℝ≥0∞) ^ (k + 1)) • Measure.map (harmonicCombToothSeg k) μIcc
  change (Measure.map harmonicCombBaseSeg μIcc + Measure.map harmonicCombLimitSeg μIcc +
    Measure.sum toothMeas) U ≠ 0
  rw [add_apply, add_apply]
  rcases mem_harmonicCombSet_iff.mp q.property with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨n, hx, hy⟩
  · have hq_eq : harmonicCombBaseSeg q.val.1 = q := by
      apply HarmonicComb.ext
      exact Prod.ext (max_zero_min_one_eq_of_mem hx) hy.symm
    have hpos : 0 < (Measure.map harmonicCombBaseSeg μIcc) U := by
      rw [Measure.map_apply continuous_harmonicCombBaseSeg.measurable hU.measurableSet]
      exact restrict_Icc_pos_of_isOpen_of_mem (hU.preimage continuous_harmonicCombBaseSeg)
        (by simpa [hq_eq] using hqU) hx
    exact ne_of_gt (hpos.trans_le (le_self_add.trans le_self_add))
  · have hq_eq : harmonicCombLimitSeg q.val.2 = q := by
      apply HarmonicComb.ext
      exact Prod.ext hx.symm (max_zero_min_one_eq_of_mem hy)
    have hpos : 0 < (Measure.map harmonicCombLimitSeg μIcc) U := by
      rw [Measure.map_apply continuous_harmonicCombLimitSeg.measurable hU.measurableSet]
      exact restrict_Icc_pos_of_isOpen_of_mem (hU.preimage continuous_harmonicCombLimitSeg)
        (by simpa [hq_eq] using hqU) hy
    exact ne_of_gt (hpos.trans_le (le_add_left le_rfl |>.trans le_self_add))
  · have hq_eq : harmonicCombToothSeg n q.val.2 = q := by
      apply HarmonicComb.ext
      exact Prod.ext hx.symm (max_zero_min_one_eq_of_mem hy)
    have hpos_seg : 0 < (Measure.map (harmonicCombToothSeg n) μIcc) U := by
      rw [Measure.map_apply (continuous_harmonicCombToothSeg n).measurable hU.measurableSet]
      exact restrict_Icc_pos_of_isOpen_of_mem (hU.preimage (continuous_harmonicCombToothSeg n))
        (by simpa [hq_eq] using hqU) hy
    have hw_pos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ (n + 1) :=
      ENNReal.pow_pos (by simp) _
    have hpos_n : 0 < toothMeas n U := by
      dsimp only [toothMeas]
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_pos hw_pos.ne' hpos_seg.ne'
    have hle_sum : toothMeas n U ≤ (Measure.sum toothMeas) U :=
      Measure.le_sum toothMeas n U
    exact ne_of_gt (hpos_n.trans_le (hle_sum.trans (le_add_left le_rfl)))

end BorelConstruction

/-- Measurable space structure on `HarmonicComb`, defined as the null-measurable completion of
`borel HarmonicComb` with respect to `harmonicCombBorelMeasure`. -/
noncomputable instance instMeasurableSpaceHarmonicComb : MeasurableSpace HarmonicComb :=
  @NullMeasurableSpace.instMeasurableSpace HarmonicComb (borel HarmonicComb)
    harmonicCombBorelMeasure

/-- Complete finite Borel measure on `HarmonicComb`, obtained by completing
`harmonicCombBorelMeasure`. -/
noncomputable def harmonicCombMeasure : Measure HarmonicComb :=
  @Measure.completion HarmonicComb (borel HarmonicComb) harmonicCombBorelMeasure

/-- Unfolding identity for `harmonicCombMeasure`. -/
theorem harmonicCombMeasure_def :
    harmonicCombMeasure =
      @Measure.completion HarmonicComb (borel HarmonicComb) harmonicCombBorelMeasure :=
  rfl

@[simp]
theorem coe_harmonicCombMeasure :
    (harmonicCombMeasure : Set HarmonicComb → ℝ≥0∞) = harmonicCombBorelMeasure :=
  rfl

/-- `harmonicCombMeasure` agrees setwise with `harmonicCombBorelMeasure`. -/
theorem harmonicCombMeasure_apply (s : Set HarmonicComb) :
    harmonicCombMeasure s = harmonicCombBorelMeasure s :=
  rfl

/-- Total mass of `harmonicCombMeasure` on `HarmonicComb` equals `3`. -/
theorem harmonicCombMeasure_univ : harmonicCombMeasure Set.univ = 3 :=
  harmonicCombBorelMeasure_univ

/-- Every open subset of `HarmonicComb` is measurable in its completed Borel σ-algebra. -/
instance instOpensMeasurableSpaceHarmonicComb : OpensMeasurableSpace HarmonicComb :=
  ⟨fun _ hs ↦
    @MeasurableSet.nullMeasurableSet HarmonicComb (borel HarmonicComb)
      harmonicCombBorelMeasure _ hs⟩

/-- `harmonicCombMeasure` is a complete measure. -/
instance instIsCompleteHarmonicCombMeasure : harmonicCombMeasure.IsComplete :=
  @Measure.completion.isComplete HarmonicComb (borel HarmonicComb) harmonicCombBorelMeasure

/-- `harmonicCombMeasure` is a finite measure on `HarmonicComb`. -/
instance instIsFiniteMeasureHarmonicCombMeasure : IsFiniteMeasure harmonicCombMeasure :=
  ⟨by rw [harmonicCombMeasure_univ]; exact ENNReal.coe_lt_top⟩

/-- `harmonicCombMeasure` is outer regular. -/
instance instOuterRegularHarmonicCombMeasure : harmonicCombMeasure.OuterRegular := by
  refine ⟨fun A _ r hr ↦ ?_⟩
  have h_out : @Measure.OuterRegular HarmonicComb (borel HarmonicComb) _ harmonicCombBorelMeasure :=
    harmonicCombBorelMeasure_outerRegular
  exact @Set.exists_isOpen_lt_of_lt HarmonicComb (borel HarmonicComb)
    harmonicCombBorelMeasure _ h_out A r hr

/-- `harmonicCombMeasure` is strictly positive on every nonempty open subset of `HarmonicComb`. -/
instance instIsOpenPosMeasureHarmonicCombMeasure : harmonicCombMeasure.IsOpenPosMeasure :=
  ⟨harmonicCombBorelMeasure_open_pos⟩

/-- Every subset `E` of `HarmonicComb` is contained in a Borel-measurable set `B` of equal
`harmonicCombMeasure` (Borel regularity). -/
theorem exists_borel_superset_measure_eq (E : Set HarmonicComb) :
    ∃ B : Set HarmonicComb,
      @MeasurableSet HarmonicComb (borel HarmonicComb) B ∧
        E ⊆ B ∧ harmonicCombMeasure B = harmonicCombMeasure E :=
  ⟨@toMeasurable HarmonicComb (borel HarmonicComb) harmonicCombBorelMeasure E,
    @measurableSet_toMeasurable HarmonicComb (borel HarmonicComb) harmonicCombBorelMeasure E,
    @subset_toMeasurable HarmonicComb (borel HarmonicComb) harmonicCombBorelMeasure E,
    @measure_toMeasurable HarmonicComb (borel HarmonicComb) harmonicCombBorelMeasure E⟩

/-- Every metric ball of positive radius in `HarmonicComb` has strictly positive and finite
measure under `harmonicCombMeasure`. -/
theorem harmonicComb_measure_ball_pos_and_lt_top (x : HarmonicComb) {r : ℝ} (hr : 0 < r) :
    0 < harmonicCombMeasure (Metric.ball x r) ∧ harmonicCombMeasure (Metric.ball x r) < ⊤ :=
  ⟨Metric.isOpen_ball.measure_pos harmonicCombMeasure (Metric.nonempty_ball.mpr hr),
    measure_lt_top harmonicCombMeasure (Metric.ball x r)⟩

end Papers.arxiv_2605_22674
