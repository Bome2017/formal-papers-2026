module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Belcheva, N. Zlateva, "Perturbation
   method for non-convex variational problems", arXiv:2606.09053,
   https://arxiv.org/abs/2606.09053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09053.Defs

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.LocallyConvex.WeakSpace

/-!
# Topology `τ` and Generalized Cantor Lemma

This module establishes the basic topological properties of the intermediate topology `τ` on
`L²([0, 1], X)`, proves the Generalized Cantor Lemma for complete metric spaces equipped with
a compatible lower semicontinuous topology, and specializes it to closed subsets of `L²([0, 1], X)`
from Section 3 of H. Belcheva and N. Zlateva, *Perturbation method for
non-convex variational problems* (`arXiv:2606.09053`).

## Main declarations

- `Papers.arxiv_2606_09053.tendsto_tauTopology_iff`: Sequential convergence in `τ` is
  characterized by weak convergence of `v_n` and norm convergence of `φ(v_n)`.
- `Papers.arxiv_2606_09053.tauTopology_le_norm` and
  `Papers.arxiv_2606_09053.weakTopology_le_tauTopology`: `τ` lies between the weak topology
  and the norm topology on `L²([0, 1], X)`.
- `Papers.arxiv_2606_09053.isTopologicalAddGroup_tauTopology` and
  `Papers.arxiv_2606_09053.continuousSMul_tauTopology`: `(L²([0, 1], X), τ)` is a topological
  vector space.
- `Papers.arxiv_2606_09053.generalized_cantor_lemma`: Nested nonempty sequentially `τ̄`-closed
  sets whose measure of sequential `τ̄`-non-compactness tends to `0` have nonempty intersection.
- `Papers.arxiv_2606_09053.cantor_lemma_tauTopology`: Specialization of the Generalized Cantor
  Lemma to nonempty closed subsets `S ⊆ L²([0, 1], X)` equipped with the `τ` topology.

## Source correspondence

- `PetrurbMethod_v2.tex`, Section 3.
-/

public section

namespace Papers.arxiv_2606_09053

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

section TauTopology

private def TauL2 (X : Type*) [NormedAddCommGroup X] : Type _ :=
  L2Unit X

private noncomputable instance {X : Type*} [NormedAddCommGroup X] :
    AddCommGroup (TauL2 X) :=
  inferInstanceAs (AddCommGroup (L2Unit X))

private noncomputable instance {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Module ℝ (TauL2 X) :=
  inferInstanceAs (Module ℝ (L2Unit X))

private noncomputable instance {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    TopologicalSpace (TauL2 X) :=
  tauTopology X

private def ofL2 {X : Type*} [NormedAddCommGroup X] (v : L2Unit X) : TauL2 X :=
  v

private def toL2 {X : Type*} [NormedAddCommGroup X] (v : TauL2 X) : L2Unit X :=
  v

private noncomputable def tauGraphMap (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    TauL2 X → WeakSpace ℝ (L2Unit X) × L2Unit X :=
  fun v => (toWeakSpace ℝ (L2Unit X) (toL2 v), volterraOp (toL2 v))

private theorem isInducing_tauGraphMap (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Topology.IsInducing (tauGraphMap X) :=
  ⟨tauTopology_def X⟩

/-- Sequential convergence in `tauTopology X` is equivalent to weak convergence of the sequence
and norm convergence of its Volterra primitives. -/
theorem tendsto_tauTopology_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v : ℕ → L2Unit X} {v₀ : L2Unit X} :
    Tendsto v atTop (@nhds _ (tauTopology X) v₀) ↔
      Tendsto (fun n => toWeakSpace ℝ (L2Unit X) (v n)) atTop
        (nhds (toWeakSpace ℝ (L2Unit X) v₀)) ∧
      Tendsto (fun n => volterraOp (v n)) atTop (nhds (volterraOp v₀)) := by
  change Tendsto (fun n => ofL2 (v n)) atTop (nhds (ofL2 v₀)) ↔ _
  rw [(isInducing_tauGraphMap X).tendsto_nhds_iff, nhds_prod_eq, tendsto_prod_iff']
  rfl

/-- The intermediate topology `τ` is coarser than the norm topology on `L²([0, 1], X)`. -/
theorem tauTopology_le_norm (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (inferInstance : TopologicalSpace (L2Unit X)) ≤ tauTopology X := by
  rw [← continuous_id_iff_le]
  change Continuous (ofL2 : L2Unit X → TauL2 X)
  rw [(isInducing_tauGraphMap X).continuous_iff]
  refine Continuous.prodMk ?_ volterraOp.continuous
  have hweak : (fun x : L2Unit X => toWeakSpace ℝ (L2Unit X) (toL2 (ofL2 x))) =
      toWeakSpaceCLM ℝ (L2Unit X) := by
    ext v
    exact (toWeakSpaceCLM_eq_toWeakSpace (𝕜 := ℝ) (E := L2Unit X) v).symm
  rw [hweak]
  exact (toWeakSpaceCLM ℝ (L2Unit X)).continuous

/-- The intermediate topology `τ` is finer than the weak topology on `L²([0, 1], X)`
(in Mathlib's `TopologicalSpace` order, finer topologies are smaller: `tauTopology X ≤ weak`). -/
theorem weakTopology_le_tauTopology (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    tauTopology X ≤ TopologicalSpace.induced (toWeakSpace ℝ (L2Unit X)) inferInstance := by
  rw [← continuous_id_iff_le]
  change @Continuous (TauL2 X) (L2Unit X) inferInstance
    (TopologicalSpace.induced (toWeakSpace ℝ (L2Unit X)) inferInstance) toL2
  rw [continuous_induced_rng]
  exact continuous_fst.comp (isInducing_tauGraphMap X).continuous

private noncomputable instance instIsTopologicalAddGroupTauL2
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsTopologicalAddGroup (TauL2 X) where
  continuous_add := by
    rw [(isInducing_tauGraphMap X).continuous_iff]
    have heq : (tauGraphMap X ∘ fun p : TauL2 X × TauL2 X => p.1 + p.2) =
        fun p => tauGraphMap X p.1 + tauGraphMap X p.2 := by
      funext p
      exact Prod.ext (map_add (toWeakSpace ℝ (L2Unit X)) (toL2 p.1) (toL2 p.2))
        (map_add volterraOp (toL2 p.1) (toL2 p.2))
    rw [heq]
    exact ((isInducing_tauGraphMap X).continuous.comp continuous_fst).add
      ((isInducing_tauGraphMap X).continuous.comp continuous_snd)
  continuous_neg := by
    rw [(isInducing_tauGraphMap X).continuous_iff]
    have heq : (tauGraphMap X ∘ fun v : TauL2 X => -v) = fun v => -tauGraphMap X v := by
      funext v
      exact Prod.ext (map_neg (toWeakSpace ℝ (L2Unit X)) (toL2 v))
        (map_neg volterraOp (toL2 v))
    rw [heq]
    exact (isInducing_tauGraphMap X).continuous.neg

/-- Addition and negation on `L²([0, 1], X)` are continuous in `tauTopology X`. -/
theorem isTopologicalAddGroup_tauTopology (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    @IsTopologicalAddGroup (L2Unit X) (tauTopology X) _ :=
  instIsTopologicalAddGroupTauL2

private noncomputable instance instContinuousSMulTauL2
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ContinuousSMul ℝ (TauL2 X) := by
  refine (isInducing_tauGraphMap X).continuousSMul continuous_id ?_
  intro c v
  exact Prod.ext (map_smul (toWeakSpace ℝ (L2Unit X)) c (toL2 v))
    (map_smul volterraOp c (toL2 v))

/-- Real scalar multiplication on `L²([0, 1], X)` is continuous in `tauTopology X`. -/
theorem continuousSMul_tauTopology (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    @ContinuousSMul ℝ (L2Unit X) _ _ (tauTopology X) :=
  instContinuousSMulTauL2

private theorem lowerSemicontinuous_norm_tauL2
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    LowerSemicontinuous (fun v : TauL2 X => ‖toL2 v‖) := by
  have hq : QuasiconvexOn ℝ univ (norm : L2Unit X → ℝ) :=
    (convexOn_norm convex_univ).quasiconvexOn
  have hlsc_weak :
      LowerSemicontinuous fun u : WeakSpace ℝ (L2Unit X) =>
        ‖(toWeakSpace ℝ (L2Unit X)).symm u‖ :=
    hq.lowerSemicontinuous_comp_toWeakSpace_symm continuous_norm.lowerSemicontinuous
  have hcont_weak : Continuous (fun v : TauL2 X => toWeakSpace ℝ (L2Unit X) (toL2 v)) :=
    continuous_fst.comp (isInducing_tauGraphMap X).continuous
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  have hopen := lowerSemicontinuous_iff_isOpen_preimage.mp hlsc_weak y
  have hpre : ((fun v : TauL2 X => ‖toL2 v‖) ⁻¹' Ioi y) =
      (fun v : TauL2 X => toWeakSpace ℝ (L2Unit X) (toL2 v)) ⁻¹'
        ((fun u : WeakSpace ℝ (L2Unit X) => ‖(toWeakSpace ℝ (L2Unit X)).symm u‖) ⁻¹' Ioi y) := by
    ext v
    simp
  rw [hpre]
  exact hcont_weak.isOpen_preimage _ hopen

private theorem dist_le_liminf_tauTopology
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {z w : L2Unit X} {u v : ℕ → L2Unit X}
    (hu : Tendsto u atTop (@nhds _ (tauTopology X) z))
    (hv : Tendsto v atTop (@nhds _ (tauTopology X) w)) :
    (dist z w : EReal) ≤ Filter.liminf (fun n => (dist (u n) (v n) : EReal)) atTop := by
  have hu' : Tendsto (fun n : ℕ => ofL2 (u n)) atTop (nhds (ofL2 z)) := hu
  have hv' : Tendsto (fun n : ℕ => ofL2 (v n)) atTop (nhds (ofL2 w)) := hv
  have hsub : Tendsto (fun n : ℕ => ofL2 (u n) - ofL2 (v n)) atTop
      (nhds (ofL2 z - ofL2 w)) :=
    hu'.sub hv'
  have hlsc_real : LowerSemicontinuous (fun v : TauL2 X => ‖toL2 v‖) :=
    lowerSemicontinuous_norm_tauL2
  have hlsc_ereal : LowerSemicontinuous fun x : TauL2 X => (‖toL2 x‖ : EReal) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    cases a using EReal.rec with
    | bot =>
      have hpre : ((fun x : TauL2 X => (‖toL2 x‖ : EReal)) ⁻¹' Ioi ⊥) = univ := by
        ext x
        simp [EReal.bot_lt_coe]
      rw [hpre]
      exact isOpen_univ
    | top =>
      have hpre : ((fun x : TauL2 X => (‖toL2 x‖ : EReal)) ⁻¹' Ioi ⊤) = ∅ := by
        ext x
        simp
      rw [hpre]
      exact isOpen_empty
    | coe r =>
      have hpre : ((fun x : TauL2 X => (‖toL2 x‖ : EReal)) ⁻¹' Ioi (r : EReal)) =
          (fun x : TauL2 X => ‖toL2 x‖) ⁻¹' Ioi r := by
        ext x
        simp [EReal.coe_lt_coe_iff]
      rw [hpre]
      exact lowerSemicontinuous_iff_isOpen_preimage.mp hlsc_real r
  simp only [dist_eq_norm]
  refine le_of_forall_lt fun a ha => ?_
  cases a using EReal.rec with
  | bot =>
    have hopen : IsOpen ((fun x : TauL2 X => (‖toL2 x‖ : EReal)) ⁻¹' Ioi ⊥) :=
      lowerSemicontinuous_iff_isOpen_preimage.mp hlsc_ereal ⊥
    have hev : ∀ᶠ n in atTop, (⊥ : EReal) < (‖toL2 (ofL2 (u n) - ofL2 (v n))‖ : EReal) :=
      hsub.eventually (hopen.mem_nhds ha)
    have h0 : (0 : EReal) ≤
        Filter.liminf (fun n => (‖toL2 (ofL2 (u n) - ofL2 (v n))‖ : EReal)) atTop :=
      Filter.le_liminf_of_le (a := (0 : EReal)) (by isBoundedDefault)
        (hev.mono fun n _ => EReal.coe_nonneg.mpr (norm_nonneg _))
    exact (EReal.bot_lt_coe 0).trans_le h0
  | top =>
    exact absurd ha (not_top_lt)
  | coe r =>
    have hr : r < ‖z - w‖ := EReal.coe_lt_coe_iff.mp ha
    let r' : ℝ := (r + ‖z - w‖) / 2
    have hr1 : (r : EReal) < (r' : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by dsimp only [r']; linarith)
    have hr2 : (r' : EReal) < (‖toL2 (ofL2 z - ofL2 w)‖ : EReal) := by
      change (r' : EReal) < (‖z - w‖ : EReal)
      exact EReal.coe_lt_coe_iff.mpr (by dsimp only [r']; linarith)
    have hopen : IsOpen ((fun x : TauL2 X => (‖toL2 x‖ : EReal)) ⁻¹' Ioi (r' : EReal)) :=
      lowerSemicontinuous_iff_isOpen_preimage.mp hlsc_ereal (r' : EReal)
    have hev : ∀ᶠ n in atTop, (r' : EReal) < (‖toL2 (ofL2 (u n) - ofL2 (v n))‖ : EReal) :=
      hsub.eventually (hopen.mem_nhds hr2)
    exact hr1.trans_le
      (Filter.le_liminf_of_le (a := (r' : EReal)) (by isBoundedDefault)
        (hev.mono fun _ hn => hn.le))

private theorem exists_thickening_subset_of_isOpen_tauTopology
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : L2Unit X} {U : Set (L2Unit X)}
    (hU : @IsOpen _ (tauTopology X) U) (hxU : x ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ V : Set (L2Unit X),
      @IsOpen _ (tauTopology X) V ∧ x ∈ V ∧ metricThickening dist V ε ⊆ U := by
  let U' : Set (TauL2 X) := ofL2 ⁻¹' U
  have hU' : IsOpen U' := hU
  have hxU' : ofL2 x ∈ U' := hxU
  have hcont_add : ContinuousAt (fun p : TauL2 X × TauL2 X => p.1 + p.2) (ofL2 x, 0) :=
    continuous_add.continuousAt
  have hnhds : U' ∈ nhds (ofL2 x + 0) := by
    rw [add_zero]
    exact hU'.mem_nhds hxU'
  obtain ⟨V, hV_nhds, W, hW_nhds, hVW⟩ := mem_nhds_prod_iff.mp (hcont_add hnhds)
  obtain ⟨V₀, hV₀V, hV₀_open, hxV₀⟩ := mem_nhds_iff.mp hV_nhds
  obtain ⟨W₀, hW₀W, hW₀_open, h0W₀⟩ := mem_nhds_iff.mp hW_nhds
  have hW₀_norm : @IsOpen (L2Unit X) inferInstance (toL2 ⁻¹' W₀) :=
    tauTopology_le_norm X (toL2 ⁻¹' W₀) hW₀_open
  obtain ⟨δ, hδ_pos, hball⟩ := (@Metric.isOpen_iff (L2Unit X) _ (toL2 ⁻¹' W₀)).mp hW₀_norm 0 h0W₀
  refine ⟨δ / 2, half_pos hδ_pos, toL2 ⁻¹' V₀, hV₀_open, hxV₀, ?_⟩
  rintro z ⟨y, hyV₀, hzy⟩
  have hyW_mem : ofL2 z - ofL2 y ∈ W₀ := by
    change z - y ∈ toL2 ⁻¹' W₀
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    rw [dist_eq_norm] at hzy
    linarith
  have hprod : (ofL2 y, ofL2 z - ofL2 y) ∈ V ×ˢ W := ⟨hV₀V hyV₀, hW₀W hyW_mem⟩
  have hsum : ofL2 y + (ofL2 z - ofL2 y) ∈ U' := hVW hprod
  change y + (z - y) ∈ U at hsum
  simpa only [add_sub_cancel] using hsum

end TauTopology

section GeneralizedCantor

private theorem exists_thickening_of_seqNoncompactness_lt
    {M : Type*} (τ : TopologicalSpace M) (d : M → M → ℝ)
    {B : Set M} {b : ℝ} (hb : 0 < b)
    (hlt : seqNoncompactness τ d B < ENNReal.ofReal b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < b ∧ ∃ C : Set M, @IsSeqCompact M τ C ∧ B ⊆ metricThickening d C ε := by
  obtain ⟨ε₀, _, hε₀_lt, C, hC, hBC⟩ :=
    exists_isSeqCompact_of_seqNoncompactness_lt hb hlt
  refine ⟨max ε₀ (b / 2), lt_of_lt_of_le (half_pos hb) (le_max_right _ _),
    max_lt hε₀_lt (half_lt_self hb), C, hC, ?_⟩
  intro x hxB
  obtain ⟨y, hyC, hxy⟩ := hBC hxB
  exact ⟨y, hyC, hxy.trans (le_max_left _ _)⟩

private structure ApproxData (M : Type*) where
  m : ℕ
  ε : ℝ
  C : Set M
  hε : 0 < ε

private theorem exists_next_approx_data
    {M : Type*} (τ : TopologicalSpace M) (d : M → M → ℝ)
    {A : ℕ → Set M}
    (hmu : Tendsto (fun n => seqNoncompactness τ d (A n)) atTop (nhds 0))
    (k : ℕ) (p : ApproxData M) :
    ∃ q : ApproxData M,
      p.m < q.m ∧
      q.ε ≤ p.ε ∧
      q.ε ≤ 1 / (((k + 1 : ℕ) : ℝ) + 1) ∧
      @IsSeqCompact M τ q.C ∧
      A q.m ⊆ metricThickening d q.C q.ε := by
  let b : ℝ := min (1 / (((k + 1 : ℕ) : ℝ) + 1)) (p.ε / 2)
  have hb_pos : 0 < b := lt_min (by positivity) (half_pos p.hε)
  have hlt : ∀ᶠ n in atTop, seqNoncompactness τ d (A n) < ENNReal.ofReal b :=
    hmu.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hb_pos))
  obtain ⟨m', hm'_ge, hm'_lt⟩ := ((eventually_ge_atTop (p.m + 1)).and hlt).exists
  obtain ⟨ε', hε'_pos, hε'_lt, C', hC', hAC'⟩ :=
    exists_thickening_of_seqNoncompactness_lt τ d hb_pos hm'_lt
  refine ⟨⟨m', ε', C', hε'_pos⟩, Nat.lt_of_succ_le hm'_ge, ?_, ?_, hC', hAC'⟩
  · exact hε'_lt.le.trans ((min_le_right _ _).trans (half_le_self p.hε.le))
  · exact hε'_lt.le.trans (min_le_left _ _)

private theorem exists_approx_seq_data
    {M : Type*} (τ : TopologicalSpace M) (d : M → M → ℝ)
    {A : ℕ → Set M}
    (hmu : Tendsto (fun n => seqNoncompactness τ d (A n)) atTop (nhds 0)) :
    ∃ (m : ℕ → ℕ) (ε : ℕ → ℝ) (C : ℕ → Set M),
      StrictMono m ∧
      (∀ k : ℕ, 0 < ε k) ∧
      Antitone ε ∧
      Tendsto ε atTop (nhds 0) ∧
      (∀ k : ℕ, @IsSeqCompact M τ (C k)) ∧
      (∀ k : ℕ, A (m k) ⊆ metricThickening d (C k) (ε k)) := by
  have hlt0 : ∀ᶠ n in atTop, seqNoncompactness τ d (A n) < ENNReal.ofReal 1 :=
    hmu.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr zero_lt_one))
  obtain ⟨m₀, hm₀_lt⟩ := hlt0.exists
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, C₀, hC₀, hAC₀⟩ :=
    exists_thickening_of_seqNoncompactness_lt τ d zero_lt_one hm₀_lt
  let p₀ : ApproxData M := ⟨m₀, ε₀, C₀, hε₀_pos⟩
  let seq : ℕ → ApproxData M :=
    Nat.rec p₀ fun k p => Classical.choose (exists_next_approx_data τ d hmu k p)
  have hstep : ∀ k : ℕ,
      (seq k).m < (seq (k + 1)).m ∧
      (seq (k + 1)).ε ≤ (seq k).ε ∧
      (seq (k + 1)).ε ≤ 1 / (((k + 1 : ℕ) : ℝ) + 1) ∧
      @IsSeqCompact M τ (seq (k + 1)).C ∧
      A (seq (k + 1)).m ⊆ metricThickening d (seq (k + 1)).C (seq (k + 1)).ε :=
    fun k => Classical.choose_spec (exists_next_approx_data τ d hmu k (seq k))
  refine ⟨fun k => (seq k).m, fun k => (seq k).ε, fun k => (seq k).C,
    strictMono_nat_of_lt_succ fun k => (hstep k).1,
    fun k => (seq k).hε,
    antitone_nat_of_succ_le fun k => (hstep k).2.1,
    ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun k => (seq k).hε.le) fun k => ?_
    cases k with
    | zero =>
      dsimp only [seq, p₀]
      norm_num
      exact hε₀_lt.le
    | succ k =>
      exact (hstep k).2.2.1
  · intro k
    cases k with
    | zero => exact hC₀
    | succ k => exact (hstep k).2.2.2.1
  · intro k
    cases k with
    | zero => exact hAC₀
    | succ k => exact (hstep k).2.2.2.2

private structure CantorLevel (M : Type*) where
  σ : ℕ → ℕ
  y : ℕ → M
  z : M

private def CantorLevel.Valid {M : Type*} (τ : TopologicalSpace M) (d : M → M → ℝ)
    (x' : ℕ → M) (ε : ℕ → ℝ) (k : ℕ) (L : CantorLevel M) : Prop :=
  StrictMono L.σ ∧
  (∀ n : ℕ, k ≤ L.σ n) ∧
  (∀ n : ℕ, d (x' (L.σ n)) (L.y n) ≤ ε k) ∧
  Tendsto L.y atTop (@nhds M τ L.z)

private theorem exists_next_cantor_level
    {M : Type*} (τ : TopologicalSpace M) (d : M → M → ℝ)
    {x' : ℕ → M} {ε : ℕ → ℝ} {C : ℕ → Set M}
    (hC : ∀ k : ℕ, @IsSeqCompact M τ (C k))
    (hx' : ∀ k n : ℕ, k ≤ n → x' n ∈ metricThickening d (C k) (ε k))
    (k : ℕ) (L : CantorLevel M) (hL : L.Valid τ d x' ε k) :
    ∃ L' : CantorLevel M,
      L'.Valid τ d x' ε (k + 1) ∧ ∀ n : ℕ, ∃ r : ℕ, L'.σ n = L.σ r := by
  have hs_ge : ∀ n : ℕ, k + 1 ≤ L.σ (n + 1) := by
    intro n
    have hlt : L.σ 0 < L.σ (n + 1) := hL.1 (Nat.succ_pos n)
    have hge0 : k ≤ L.σ 0 := hL.2.1 0
    omega
  have hex : ∀ n : ℕ, ∃ w ∈ C (k + 1), d (x' (L.σ (n + 1))) w ≤ ε (k + 1) :=
    fun n => hx' (k + 1) (L.σ (n + 1)) (hs_ge n)
  let w : ℕ → M := fun n => Classical.choose (hex n)
  have hw_mem : ∀ n : ℕ, w n ∈ C (k + 1) := fun n => (Classical.choose_spec (hex n)).1
  have hw_dist : ∀ n : ℕ, d (x' (L.σ (n + 1))) (w n) ≤ ε (k + 1) :=
    fun n => (Classical.choose_spec (hex n)).2
  have hsub := (hC (k + 1)) hw_mem
  let z' : M := Classical.choose hsub
  let ν : ℕ → ℕ := Classical.choose (Classical.choose_spec hsub).2
  have hν_spec := Classical.choose_spec (Classical.choose_spec hsub).2
  refine ⟨⟨fun n => L.σ (ν n + 1), fun n => w (ν n), z'⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hL.1.comp (fun a b hab => Nat.add_lt_add_right (hν_spec.1 hab) 1)
  · intro n
    exact hs_ge (ν n)
  · intro n
    exact hw_dist (ν n)
  · exact hν_spec.2
  · intro n
    exact ⟨ν n + 1, rfl⟩

private theorem exists_diagonal_tower
    {M : Type*} (τ : TopologicalSpace M) (d : M → M → ℝ)
    {x' : ℕ → M} {ε : ℕ → ℝ} {C : ℕ → Set M}
    (hC : ∀ k : ℕ, @IsSeqCompact M τ (C k))
    (hx' : ∀ k n : ℕ, k ≤ n → x' n ∈ metricThickening d (C k) (ε k)) :
    ∃ (σ : ℕ → ℕ → ℕ) (y : ℕ → ℕ → M) (z : ℕ → M),
      (∀ k : ℕ, StrictMono (σ k)) ∧
      (∀ k n : ℕ, k ≤ σ k n) ∧
      (∀ k n : ℕ, d (x' (σ k n)) (y k n) ≤ ε k) ∧
      (∀ k : ℕ, Tendsto (y k) atTop (@nhds M τ (z k))) ∧
      (∀ k j : ℕ, k ≤ j → ∀ n : ℕ, ∃ r : ℕ, σ j n = σ k r) := by
  have hex₀ : ∀ n : ℕ, ∃ w ∈ C 0, d (x' n) w ≤ ε 0 := fun n => hx' 0 n (Nat.zero_le n)
  let w₀ : ℕ → M := fun n => Classical.choose (hex₀ n)
  have hw₀_mem : ∀ n : ℕ, w₀ n ∈ C 0 := fun n => (Classical.choose_spec (hex₀ n)).1
  have hw₀_dist : ∀ n : ℕ, d (x' n) (w₀ n) ≤ ε 0 := fun n => (Classical.choose_spec (hex₀ n)).2
  have hsub₀ := (hC 0) hw₀_mem
  let z₀ : M := Classical.choose hsub₀
  let ν₀ : ℕ → ℕ := Classical.choose (Classical.choose_spec hsub₀).2
  have hν₀_spec := Classical.choose_spec (Classical.choose_spec hsub₀).2
  let L₀ : CantorLevel M := ⟨ν₀, fun n => w₀ (ν₀ n), z₀⟩
  have hL₀ : L₀.Valid τ d x' ε 0 :=
    ⟨hν₀_spec.1, fun n => Nat.zero_le _, fun n => hw₀_dist (ν₀ n), hν₀_spec.2⟩
  let tower : (k : ℕ) → {L : CantorLevel M // L.Valid τ d x' ε k} :=
    Nat.rec ⟨L₀, hL₀⟩ fun k L =>
      let h := exists_next_cantor_level τ d hC hx' k L.1 L.2
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  refine ⟨fun k => (tower k).1.σ, fun k => (tower k).1.y, fun k => (tower k).1.z,
    fun k => (tower k).2.1, fun k => (tower k).2.2.1, fun k => (tower k).2.2.2.1,
    fun k => (tower k).2.2.2.2, ?_⟩
  intro k j hkj
  induction hkj with
  | refl =>
    intro n
    exact ⟨n, rfl⟩
  | @step j hkj ih =>
    intro n
    obtain ⟨r₁, hr₁⟩ :=
      (Classical.choose_spec (exists_next_cantor_level τ d hC hx' j (tower j).1 (tower j).2)).2 n
    obtain ⟨r₀, hr₀⟩ := ih r₁
    exact ⟨r₀, hr₁.trans hr₀⟩

/-- **Generalized Cantor Lemma**: Let `(M, τ)` be a topological space
and `d` a complete metric on `M` that is sequentially `τ`-lower semicontinuous and satisfies the
neighborhood-thickening compatibility condition. Any nested sequence of nonempty sequentially
`τ`-closed subsets `A n ⊆ M` whose measure of sequential `τ`-non-compactness tends to `0` has
nonempty intersection. -/
theorem generalized_cantor_lemma {M : Type*} (τ : TopologicalSpace M)
    [instMetric : MetricSpace M] [CompleteSpace M]
    (hd_lsc : ∀ (z : M) (u : ℕ → M), Tendsto u atTop (@nhds M τ z) →
      ∀ (w : M) (v : ℕ → M), Tendsto v atTop (@nhds M τ w) →
        (dist z w : EReal) ≤ Filter.liminf (fun n => (dist (u n) (v n) : EReal)) atTop)
    (htops : ∀ x : M, ∀ U : Set M, @IsOpen M τ U → x ∈ U →
      ∃ ε : ℝ, 0 < ε ∧ ∃ V : Set M, @IsOpen M τ V ∧ x ∈ V ∧ metricThickening dist V ε ⊆ U)
    {A : ℕ → Set M} (hne : ∀ n : ℕ, (A n).Nonempty) (hanti : Antitone A)
    (hclosed : ∀ n : ℕ, @IsSeqClosed M τ (A n))
    (hmu : Tendsto (fun n => seqNoncompactness τ dist (A n)) atTop (nhds 0)) :
    (⋂ n : ℕ, A n).Nonempty := by
  obtain ⟨m, ε, C, hm_mono, hε_pos, hε_anti, hε_tendsto, hC, hAC⟩ :=
    exists_approx_seq_data τ dist hmu
  let x' : ℕ → M := fun k => Classical.choose (hne (m k))
  have hx'_mem : ∀ k : ℕ, x' k ∈ A (m k) := fun k => Classical.choose_spec (hne (m k))
  have hx'_thick : ∀ k n : ℕ, k ≤ n → x' n ∈ metricThickening dist (C k) (ε k) := by
    intro k n hkn
    exact hAC k (hanti (hm_mono.monotone hkn) (hx'_mem n))
  obtain ⟨σ, y, z, hσ_mono, hσ_ge, hxy_dist, hz_tendsto, hσ_sub⟩ :=
    exists_diagonal_tower τ dist hC hx'_thick
  have hr_tendsto : ∀ {k : ℕ} {f : ℕ → ℕ} {r : ℕ → ℕ},
      StrictMono f → (∀ n : ℕ, f n = σ k (r n)) → Tendsto r atTop atTop := by
    intro k f r hf hfr
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨σ k N, fun n hn => ?_⟩
    by_contra hlt
    push Not at hlt
    have h1 : σ k (r n) < σ k N := (hσ_mono k) hlt
    have h2 : n ≤ f n := hf.id_le n
    rw [hfr n] at h2
    omega
  have hz_dist_le : ∀ {k j : ℕ}, k ≤ j → dist (z j) (z k) ≤ 2 * ε k := by
    intro k j hkj
    let r : ℕ → ℕ := fun n => Classical.choose (hσ_sub k j hkj n)
    have hr_eq : ∀ n : ℕ, σ j n = σ k (r n) := fun n => Classical.choose_spec (hσ_sub k j hkj n)
    have hr_top : Tendsto r atTop atTop := hr_tendsto (hσ_mono j) hr_eq
    have hyk_tendsto : Tendsto (fun n => y k (r n)) atTop (@nhds M τ (z k)) :=
      (hz_tendsto k).comp hr_top
    have hdist_n : ∀ n : ℕ, dist (y j n) (y k (r n)) ≤ 2 * ε k := by
      intro n
      have h1 : dist (x' (σ j n)) (y j n) ≤ ε k := (hxy_dist j n).trans (hε_anti hkj)
      have h2 : dist (x' (σ j n)) (y k (r n)) ≤ ε k := by
        rw [hr_eq n]
        exact hxy_dist k (r n)
      calc dist (y j n) (y k (r n))
          ≤ dist (x' (σ j n)) (y j n) + dist (x' (σ j n)) (y k (r n)) := dist_triangle_left _ _ _
        _ ≤ ε k + ε k := add_le_add h1 h2
        _ = 2 * ε k := (two_mul _).symm
    have hlim_le := hd_lsc (z j) (y j) (hz_tendsto j) (z k) (fun n => y k (r n)) hyk_tendsto
    have hlim_upper : Filter.liminf (fun n => (dist (y j n) (y k (r n)) : EReal)) atTop ≤
        ((2 * ε k : ℝ) : EReal) := by
      calc Filter.liminf (fun n => (dist (y j n) (y k (r n)) : EReal)) atTop
          ≤ Filter.liminf (fun _ : ℕ => ((2 * ε k : ℝ) : EReal)) atTop :=
            Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n =>
              EReal.coe_le_coe_iff.mpr (hdist_n n))
        _ = ((2 * ε k : ℝ) : EReal) := Filter.liminf_const _
    exact EReal.coe_le_coe_iff.mp (hlim_le.trans hlim_upper)
  have hz_cauchy : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have h4ε : Tendsto (fun k => 4 * ε k) atTop (nhds 0) := by
      simpa using hε_tendsto.const_mul 4
    obtain ⟨N, hN⟩ := (h4ε.eventually (gt_mem_nhds hδ)).exists
    refine ⟨N, fun j hj l hl => ?_⟩
    calc dist (z j) (z l) ≤ dist (z j) (z N) + dist (z l) (z N) := dist_triangle_right _ _ _
      _ ≤ 2 * ε N + 2 * ε N := add_le_add (hz_dist_le hj) (hz_dist_le hl)
      _ = 4 * ε N := by ring
      _ < δ := hN
  obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hz_cauchy
  have hdiag_tendsto : Tendsto (fun k => x' (σ k k)) atTop (@nhds M τ z₀) := by
    rw [@tendsto_nhds M τ]
    intro U hU hz₀U
    obtain ⟨δ, hδ_pos, V, hV_open, hz₀V, hVU⟩ := htops z₀ U hU hz₀U
    obtain ⟨δ₁, hδ₁_pos, V₁, hV₁_open, hz₀V₁, hV₁V⟩ := htops z₀ V hV_open hz₀V
    have hev_j : ∀ᶠ j in atTop, ε j < δ ∧ dist (z j) z₀ < δ₁ :=
      (hε_tendsto.eventually (gt_mem_nhds hδ_pos)).and
        (hz₀.eventually (Metric.ball_mem_nhds z₀ hδ₁_pos))
    obtain ⟨j, hεj_lt, hzj_ball⟩ := hev_j.exists
    have hzjV : z j ∈ V :=
      hV₁V ⟨z₀, hz₀V₁, (Metric.mem_ball.mp hzj_ball).le⟩
    have hsub_diag : ∀ k : ℕ, j ≤ k → ∃ r : ℕ, σ k k = σ j r :=
      fun k hjk => hσ_sub j k hjk k
    let r : ℕ → ℕ := fun k => if hjk : j ≤ k then Classical.choose (hsub_diag k hjk) else 0
    have hr_eq : ∀ k : ℕ, j ≤ k → σ k k = σ j (r k) := by
      intro k hjk
      simp only [r, hjk, ↓reduceDIte]
      exact Classical.choose_spec (hsub_diag k hjk)
    have hr_top : Tendsto r atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      refine ⟨max j (σ j N), fun k hk => ?_⟩
      have hjk : j ≤ k := (le_max_left _ _).trans hk
      have hNk : σ j N ≤ k := (le_max_right _ _).trans hk
      by_contra hlt
      push Not at hlt
      have h1 : σ j (r k) < σ j N := (hσ_mono j) hlt
      have h2 : k ≤ σ k k := (hσ_mono k).id_le k
      rw [hr_eq k hjk] at h2
      omega
    have hyj_V : ∀ᶠ n in atTop, y j n ∈ V :=
      (hz_tendsto j).eventually (hV_open.mem_nhds hzjV)
    have hyj_rV : ∀ᶠ k in atTop, y j (r k) ∈ V := hr_top.eventually hyj_V
    filter_upwards [eventually_ge_atTop j, hyj_rV] with k hjk hykV
    apply hVU
    refine ⟨y j (r k), hykV, ?_⟩
    dsimp only
    rw [hr_eq k hjk]
    exact (hxy_dist j (r k)).trans hεj_lt.le
  refine ⟨z₀, mem_iInter.mpr fun n => ?_⟩
  have hshift_mem : ∀ i : ℕ, x' (σ (i + n) (i + n)) ∈ A n := by
    intro i
    have hle1 : n ≤ i + n := Nat.le_add_left n i
    have hle2 : i + n ≤ σ (i + n) (i + n) := (hσ_mono (i + n)).id_le (i + n)
    have hle3 : σ (i + n) (i + n) ≤ m (σ (i + n) (i + n)) := hm_mono.id_le _
    exact hanti (hle1.trans (hle2.trans hle3)) (hx'_mem _)
  have hshift_tendsto : Tendsto (fun i => x' (σ (i + n) (i + n))) atTop (@nhds M τ z₀) :=
    hdiag_tendsto.comp (tendsto_add_atTop_nat n)
  exact hclosed n hshift_mem hshift_tendsto

end GeneralizedCantor

section CantorTauTopology

private theorem iInter_nonempty_of_subset_closed {α : Type*} [TopologicalSpace α]
    {S : Set α} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    {A : ℕ → Set α} (hAS : ∀ n : ℕ, A n ⊆ S)
    (hinter : (⋂ n : ℕ, A n).Nonempty) :
    (⋂ n : ℕ, A n).Nonempty := by
  classical
  obtain ⟨s₀, hs₀⟩ := hS_ne
  obtain ⟨x, hx⟩ := hinter
  have hx_cl : x ∈ closure S := subset_closure (hAS 0 (mem_iInter.mp hx 0))
  have hx_S : x ∈ S := hS_closed.closure_eq ▸ hx_cl
  have hs₀_cl : s₀ ∈ closure S := subset_closure hs₀
  exact ⟨(⟨x, hx_S⟩ : S).1, mem_iInter.mpr fun n =>
    ((Set.mem_inter_iff x (A n) (closure S)).mpr ⟨mem_iInter.mp hx n,
      if h : x = s₀ then h ▸ hs₀_cl else hx_cl⟩).1⟩

/-- **Corollary for `(S, τ)`**: Let `S` be a nonempty closed subset of
`L²([0, 1], X)` where `X` is a Banach space. Any nested sequence of nonempty sequentially
`τ`-closed subsets `A n ⊆ S` whose measure of sequential `τ`-non-compactness tends to `0` has
nonempty intersection. -/
theorem cantor_lemma_tauTopology {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {S : Set (L2Unit X)} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    {A : ℕ → Set (L2Unit X)} (hAS : ∀ n : ℕ, A n ⊆ S) (hne : ∀ n : ℕ, (A n).Nonempty)
    (hanti : Antitone A) (hclosed : ∀ n : ℕ, @IsSeqClosed _ (tauTopology X) (A n))
    (hmu : Tendsto (fun n => seqNoncompactness (tauTopology X) dist (A n)) atTop (nhds 0)) :
    (⋂ n : ℕ, A n).Nonempty := by
  refine iInter_nonempty_of_subset_closed hS_ne hS_closed hAS ?_
  exact generalized_cantor_lemma (tauTopology X)
    (fun _ u hu _ v hv => dist_le_liminf_tauTopology hu hv)
    (fun _ _ hU hxU => exists_thickening_subset_of_isOpen_tauTopology hU hxU)
    hne hanti hclosed hmu

end CantorTauTopology

end Papers.arxiv_2606_09053
