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
public import Papers.arxiv_2606_09053.Preliminaries
public import Papers.arxiv_2606_09053.Cantor

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Sequential Lower Semicontinuity and Compactness in Topology `τ`

This module formalizes the remaining results of Section 3 of H. Belcheva and
N. Zlateva, *Perturbation method for non-convex variational problems* (`arXiv:2606.09053`), under
standard Lean axioms:

1. Sequential `τ`-lower semicontinuity of the perturbed kinetic energy `K_p`, potential `F`, and
   total variational objective `H_p = K_p + F`, together with sequential `τ`-closedness of closed
   balls, sublevel sets of `H_p`, and `δ`-approximate minimizer sets `Ω_{H_p}^{B_r}(δ)`.
2. Characterization of sequential `τ`-compactness: `A ⊆ L²([0, 1], X)` is
   sequentially `τ`-compact if and only if `A` is weakly compact and `φ(A)` is norm-compact.
3. Sequential `τ`-compactness of closed balls `L²([0, 1], X₁) ∩ B_R` for any finite-dimensional
   subspace `X₁ ⊆ X`, combining reflexivity of `L²([0, 1], X₁)` with the Arzelà–Ascoli theorem
   for the Volterra integral operator `φ`.

## Main declarations

- `Papers.arxiv_2606_09053.potential_seqLowerSemicontinuous_tauTopology`
- `Papers.arxiv_2606_09053.kinetic_seqLowerSemicontinuous_tauTopology`
- `Papers.arxiv_2606_09053.objective_seqLowerSemicontinuous_tauTopology`
- `Papers.arxiv_2606_09053.isSeqClosed_tauTopology_closedBall`
- `Papers.arxiv_2606_09053.isSeqClosed_tauTopology_sublevel_objective`
- `Papers.arxiv_2606_09053.isSeqClosed_tauTopology_deltaArgmin_objective`
- `Papers.arxiv_2606_09053.isSeqCompact_tauTopology_iff`
- `Papers.arxiv_2606_09053.isSeqCompact_tauTopology_closedBall_subspaceL2`

## Source correspondence

- `PetrurbMethod_v2.tex`, Section 3,
  Proposition on sequential `τ`-lower semicontinuity of `H_p` (lines 314–322) and
  Proposition  (lines 324–344).
-/

public section

namespace Papers.arxiv_2606_09053

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

section SeqLowerSemicontinuity

private theorem real_le_liminf_ereal_of_tendsto {α : Type*} [TopologicalSpace α]
    {g : α → ℝ} (hg : LowerSemicontinuous g) {u : ℕ → α} {u₀ : α}
    (hu : Tendsto u atTop (nhds u₀)) :
    (g u₀ : EReal) ≤ Filter.liminf (fun n => (g (u n) : EReal)) atTop := by
  refine le_of_forall_lt fun a ha => ?_
  cases a using EReal.rec with
  | bot =>
    have h0 : (g u₀ - 1 : ℝ) < g u₀ := by linarith
    have hev : ∀ᶠ n in atTop, g u₀ - 1 < g (u n) := hu.eventually (hg u₀ (g u₀ - 1) h0)
    have hle : ((g u₀ - 1 : ℝ) : EReal) ≤
        Filter.liminf (fun n => (g (u n) : EReal)) atTop :=
      Filter.le_liminf_of_le (by isBoundedDefault)
        (hev.mono fun _ hn => EReal.coe_le_coe_iff.mpr hn.le)
    exact (EReal.bot_lt_coe _).trans_le hle
  | top =>
    exact absurd ha not_top_lt
  | coe r =>
    have hr : r < g u₀ := EReal.coe_lt_coe_iff.mp ha
    let r' : ℝ := (r + g u₀) / 2
    have hr1 : (r : EReal) < (r' : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by dsimp only [r']; linarith)
    have hr2 : r' < g u₀ := by dsimp only [r']; linarith
    have hev : ∀ᶠ n in atTop, r' < g (u n) := hu.eventually (hg u₀ r' hr2)
    have hle : (r' : EReal) ≤ Filter.liminf (fun n => (g (u n) : EReal)) atTop :=
      Filter.le_liminf_of_le (by isBoundedDefault)
        (hev.mono fun _ hn => EReal.coe_le_coe_iff.mpr hn.le)
    exact hr1.trans_le hle

/-- The potential functional `F(v) = ∫₀¹ f(φ(v)(t)) dt` is sequentially `τ`-lower
semicontinuous. -/
theorem potential_seqLowerSemicontinuous_tauTopology
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f)
    {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x)
    {v : ℕ → L2Unit X} {v₀ : L2Unit X}
    (hv : Tendsto v atTop (@nhds _ (tauTopology X) v₀)) :
    potential f v₀ ≤ Filter.liminf (fun n => potential f (v n)) atTop :=
  potential_le_liminf_of_volterraOp_tendsto hf_lsc hc (tendsto_tauTopology_iff.mp hv).2

/-- The perturbed kinetic energy `K_p` is sequentially `τ`-lower semicontinuous. -/
theorem kinetic_seqLowerSemicontinuous_tauTopology
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : SquaredSeminorm X) {v : ℕ → L2Unit X} {v₀ : L2Unit X}
    (hv : Tendsto v atTop (@nhds _ (tauTopology X) v₀)) :
    (kinetic p v₀ : EReal) ≤ Filter.liminf (fun n => (kinetic p (v n) : EReal)) atTop := by
  have hw : Tendsto (fun n => toWeakSpace ℝ (L2Unit X) (v n)) atTop
      (nhds (toWeakSpace ℝ (L2Unit X) v₀)) :=
    (tendsto_tauTopology_iff.mp hv).1
  have hlsc := kinetic_weak_lowerSemicontinuous p
  simpa using real_le_liminf_ereal_of_tendsto hlsc hw

/-- The total variational objective `H_p(v) = K_p(v) + F(v)` is sequentially `τ`-lower
semicontinuous for every `p ∈ P`. -/
theorem objective_seqLowerSemicontinuous_tauTopology
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f)
    {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x)
    (p : SquaredSeminorm X) {v : ℕ → L2Unit X} {v₀ : L2Unit X}
    (hv : Tendsto v atTop (@nhds _ (tauTopology X) v₀)) :
    objective f p v₀ ≤ Filter.liminf (fun n => objective f p (v n)) atTop := by
  have hk := kinetic_seqLowerSemicontinuous_tauTopology p hv
  have hf := potential_seqLowerSemicontinuous_tauTopology hf_lsc hc hv
  calc objective f p v₀
      = (kinetic p v₀ : EReal) + potential f v₀ := objective_def f p v₀
    _ ≤ Filter.liminf (fun n => (kinetic p (v n) : EReal)) atTop +
          Filter.liminf (fun n => potential f (v n)) atTop := add_le_add hk hf
    _ ≤ Filter.liminf (fun n => (kinetic p (v n) : EReal) + potential f (v n)) atTop :=
        EReal.le_liminf_add
    _ = Filter.liminf (fun n => objective f p (v n)) atTop := rfl

/-- Every norm-closed convex subset of `L²([0, 1], X)` is sequentially `τ`-closed. -/
theorem isSeqClosed_tauTopology_of_isClosed_of_convex
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set (L2Unit X)} (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) :
    @IsSeqClosed _ (tauTopology X) S := by
  intro v v₀ hv_mem hv_lim
  have hweak_closed : IsClosed (toWeakSpace ℝ (L2Unit X) '' S) := by
    rw [← hS_closed.closure_eq, hS_conv.toWeakSpace_closure ℝ]
    exact isClosed_closure
  have hw : Tendsto (fun n => toWeakSpace ℝ (L2Unit X) (v n)) atTop
      (nhds (toWeakSpace ℝ (L2Unit X) v₀)) :=
    (tendsto_tauTopology_iff.mp hv_lim).1
  have hmem_weak : toWeakSpace ℝ (L2Unit X) v₀ ∈ toWeakSpace ℝ (L2Unit X) '' S :=
    hweak_closed.mem_of_tendsto hw
      (Filter.Eventually.of_forall fun n => mem_image_of_mem _ (hv_mem n))
  obtain ⟨w, hwS, hweq⟩ := hmem_weak
  have hv₀w : w = v₀ := (toWeakSpace ℝ (L2Unit X)).injective hweq
  rwa [← hv₀w]

/-- Every closed norm ball `Metric.closedBall 0 r` in `L²([0, 1], X)` is sequentially
`τ`-closed. -/
theorem isSeqClosed_tauTopology_closedBall
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (r : ℝ) :
    @IsSeqClosed _ (tauTopology X) (Metric.closedBall (0 : L2Unit X) r) :=
  isSeqClosed_tauTopology_of_isClosed_of_convex Metric.isClosed_closedBall (convex_closedBall 0 r)

/-- For any sequentially `τ`-closed set `S`, the sublevel set `{v ∈ S | H_p(v) ≤ a}` is
sequentially `τ`-closed. -/
theorem isSeqClosed_tauTopology_sublevel_objective
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f)
    {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x)
    (p : SquaredSeminorm X) {S : Set (L2Unit X)}
    (hS : @IsSeqClosed _ (tauTopology X) S) (a : EReal) :
    @IsSeqClosed _ (tauTopology X) {v ∈ S | objective f p v ≤ a} := by
  intro v v₀ hv_mem hv_lim
  refine ⟨hS (fun n => (hv_mem n).1) hv_lim, ?_⟩
  have hlsc := objective_seqLowerSemicontinuous_tauTopology hf_lsc hc p hv_lim
  have hliminf : Filter.liminf (fun n => objective f p (v n)) atTop ≤ a := by
    refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := (hb.and (Filter.Eventually.of_forall fun n => (hv_mem n).2)).exists
    exact hn.1.trans hn.2
  exact hlsc.trans hliminf

/-- For any norm-closed convex set `S`, the sublevel set `{v ∈ S | H_p(v) ≤ a}` is sequentially
`τ`-closed. -/
theorem isSeqClosed_tauTopology_sublevel_objective_of_isClosed_of_convex
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f)
    {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x)
    (p : SquaredSeminorm X) {S : Set (L2Unit X)}
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) (a : EReal) :
    @IsSeqClosed _ (tauTopology X) {v ∈ S | objective f p v ≤ a} :=
  isSeqClosed_tauTopology_sublevel_objective hf_lsc hc p
    (isSeqClosed_tauTopology_of_isClosed_of_convex hS_closed hS_conv) a

/-- The `δ`-approximate minimizer set `Ω_{H_p}^{B_r}(δ)` of `H_p` on any closed ball
`Metric.closedBall 0 r` is sequentially `τ`-closed. -/
theorem isSeqClosed_tauTopology_deltaArgmin_objective
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f)
    {c : ℝ} (hc : ∀ x : X, (c : EReal) ≤ f x)
    (p : SquaredSeminorm X) (r δ : ℝ) :
    @IsSeqClosed _ (tauTopology X)
      (deltaArgmin (objective f p) (Metric.closedBall (0 : L2Unit X) r) δ) :=
  isSeqClosed_tauTopology_sublevel_objective hf_lsc hc p
    (isSeqClosed_tauTopology_closedBall r)
    (sInf (objective f p '' Metric.closedBall (0 : L2Unit X) r) + (δ : EReal))

end SeqLowerSemicontinuity

section TauSeqCompactnessCharacterization

/-- **Characterization of sequential `τ`-compactness** (, first part):
A subset `A ⊆ L²([0, 1], X)` is sequentially `τ`-compact if and only if `A` is weakly compact
and `φ(A)` is norm-compact. -/
theorem isSeqCompact_tauTopology_iff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set (L2Unit X)} :
    @IsSeqCompact _ (tauTopology X) A ↔
      IsCompact (toWeakSpace ℝ (L2Unit X) '' A) ∧ IsCompact (volterraOp '' A) := by
  constructor
  · intro hA
    refine ⟨?_, ?_⟩
    · rw [TauCeti.isCompact_toWeakSpace_iff_isSeqCompact]
      intro u hu
      choose v hvA hvu using hu
      obtain ⟨v₀, hv₀A, φ, hφ_mono, hφ_conv⟩ := hA hvA
      refine ⟨toWeakSpace ℝ (L2Unit X) v₀, mem_image_of_mem _ hv₀A, φ, hφ_mono, ?_⟩
      have hw := (tendsto_tauTopology_iff.mp hφ_conv).1
      simpa [Function.comp_def, hvu] using hw
    · rw [isCompact_iff_isSeqCompact]
      intro u hu
      choose v hvA hvu using hu
      obtain ⟨v₀, hv₀A, φ, hφ_mono, hφ_conv⟩ := hA hvA
      refine ⟨volterraOp v₀, mem_image_of_mem _ hv₀A, φ, hφ_mono, ?_⟩
      have hn := (tendsto_tauTopology_iff.mp hφ_conv).2
      simpa [Function.comp_def, hvu] using hn
  · rintro ⟨hw_comp, hn_comp⟩ v hvA
    have hw_seq : IsSeqCompact (toWeakSpace ℝ (L2Unit X) '' A) :=
      TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp hw_comp
    have hn_seq : IsSeqCompact (volterraOp '' A) :=
      isCompact_iff_isSeqCompact.mp hn_comp
    obtain ⟨w₀, ⟨v₀, hv₀A, rfl⟩, φ, hφ_mono, hφ_conv⟩ :=
      hw_seq (fun n => mem_image_of_mem _ (hvA n))
    obtain ⟨u₀, _, ψ, hψ_mono, hψ_conv⟩ :=
      hn_seq (fun k => mem_image_of_mem _ (hvA (φ k)))
    let η : ℕ → ℕ := φ ∘ ψ
    have hη_mono : StrictMono η := hφ_mono.comp hψ_mono
    have hw_sub : Tendsto (fun i => toWeakSpace ℝ (L2Unit X) (v (η i))) atTop
        (nhds (toWeakSpace ℝ (L2Unit X) v₀)) :=
      hφ_conv.comp hψ_mono.tendsto_atTop
    have hn_sub : Tendsto (fun i => volterraOp (v (η i))) atTop (nhds u₀) := hψ_conv
    have hu₀_eq : u₀ = volterraOp v₀ := volterraOp_seqWeakToNormClosed hw_sub hn_sub
    rw [hu₀_eq] at hn_sub
    exact ⟨v₀, hv₀A, η, hη_mono, tendsto_tauTopology_iff.mpr ⟨hw_sub, hn_sub⟩⟩

end TauSeqCompactnessCharacterization

section FiniteDimSubspaceBallCompactness

private noncomputable def embedSubspaceL2
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (X₁ : Submodule ℝ X) :
    L2Unit X₁ →L[ℝ] L2Unit X :=
  X₁.subtypeL.compLpL 2 unitIntervalMeasure

private theorem embedSubspaceL2_ae_eq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (X₁ : Submodule ℝ X) (u : L2Unit X₁) :
    (embedSubspaceL2 X₁ u : ℝ → X) =ᵐ[unitIntervalMeasure] fun t => ((u : ℝ → X₁) t : X) :=
  ContinuousLinearMap.coeFn_compLpL X₁.subtypeL u

private theorem norm_embedSubspaceL2
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (X₁ : Submodule ℝ X) (u : L2Unit X₁) :
    ‖embedSubspaceL2 X₁ u‖ = ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  have haes1 : AEStronglyMeasurable (embedSubspaceL2 X₁ u : ℝ → X) unitIntervalMeasure :=
    (Lp.memLp (embedSubspaceL2 X₁ u)).aestronglyMeasurable
  have haes2 : AEStronglyMeasurable (u : ℝ → X₁) unitIntervalMeasure :=
    (Lp.memLp u).aestronglyMeasurable
  refine eLpNorm_congr_norm_ae haes1 haes2 ?_
  filter_upwards [embedSubspaceL2_ae_eq X₁ u] with t ht
  rw [ht]
  rfl

private theorem exists_retraction_of_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (X₁ : Submodule ℝ X) [FiniteDimensional ℝ X₁] :
    ∃ L : X →L[ℝ] X₁, ∀ x : X₁, L (x : X) = x := by
  let b := Module.finBasis ℝ X₁
  have hex : ∀ i : Fin (Module.finrank ℝ X₁),
      ∃ ψ : StrongDual ℝ X, ∀ x : X₁, ψ (x : X) = b.coord i x := by
    intro i
    let φ : StrongDual ℝ X₁ :=
      ⟨b.coord i, LinearMap.continuous_of_finiteDimensional (b.coord i)⟩
    obtain ⟨ψ, hψ, _⟩ := exists_extension_norm_eq (𝕜 := ℝ) X₁ φ
    exact ⟨ψ, fun x => hψ x⟩
  let ψ : Fin (Module.finrank ℝ X₁) → StrongDual ℝ X := fun i => Classical.choose (hex i)
  have hψ : ∀ i (x : X₁), ψ i (x : X) = b.coord i x := fun i => Classical.choose_spec (hex i)
  refine ⟨∑ i, (ψ i).smulRight (b i), fun x => ?_⟩
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, hψ]
  exact b.sum_repr x

private theorem image_embedSubspaceL2_closedBall
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (X₁ : Submodule ℝ X) [FiniteDimensional ℝ X₁] (R : ℝ) :
    embedSubspaceL2 X₁ '' Metric.closedBall (0 : L2Unit X₁) R =
      subspaceL2 X₁ ∩ Metric.closedBall (0 : L2Unit X) R := by
  ext v
  simp only [mem_image, Metric.mem_closedBall, dist_zero_right, mem_inter_iff, mem_subspaceL2_iff]
  constructor
  · rintro ⟨u, huR, rfl⟩
    refine ⟨?_, ?_⟩
    · filter_upwards [embedSubspaceL2_ae_eq X₁ u] with t ht
      rw [ht]
      exact ((u : ℝ → X₁) t).2
    · rwa [norm_embedSubspaceL2]
  · rintro ⟨hv_sub, hvR⟩
    obtain ⟨L, hL⟩ := exists_retraction_of_finiteDimensional X₁
    let u : L2Unit X₁ := L.compLpL 2 unitIntervalMeasure v
    have hu_emb : embedSubspaceL2 X₁ u = v := by
      refine Lp.ext ?_
      filter_upwards [embedSubspaceL2_ae_eq X₁ u,
        ContinuousLinearMap.coeFn_compLpL L v, hv_sub] with t h1 h2 ht
      rw [h1, h2]
      have hxt : L (X₁.subtype (⟨(v : ℝ → X) t, ht⟩ : X₁)) = ⟨(v : ℝ → X) t, ht⟩ :=
        hL ⟨(v : ℝ → X) t, ht⟩
      exact congr_arg Subtype.val hxt
    refine ⟨u, ?_, hu_emb⟩
    have hnorm_u : ‖u‖ = ‖v‖ := by
      rw [← norm_embedSubspaceL2 X₁ u, hu_emb]
    rwa [hnorm_u]

private theorem isCompact_toWeakSpace_closedBall_finiteDimensional
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (R : ℝ) :
    IsCompact (toWeakSpace ℝ (L2Unit E) '' Metric.closedBall (0 : L2Unit E) R) := by
  let d : ℕ := Module.finrank ℝ E
  let H := EuclideanSpace ℝ (Fin d)
  let e₀ : E ≃L[ℝ] H :=
    ((Module.finBasis ℝ E).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm).toContinuousLinearEquiv
  let f₁ : L2Unit E →L[ℝ] L2Unit H := e₀.toContinuousLinearMap.compLpL 2 unitIntervalMeasure
  let f₂ : L2Unit H →L[ℝ] L2Unit E := e₀.symm.toContinuousLinearMap.compLpL 2 unitIntervalMeasure
  let e : L2Unit E ≃L[ℝ] L2Unit H :=
    { toLinearEquiv :=
        { toFun := f₁
          invFun := f₂
          map_add' := f₁.map_add
          map_smul' := f₁.map_smul
          left_inv := fun u => by
            refine Lp.ext ?_
            filter_upwards [ContinuousLinearMap.coeFn_compLpL e₀.symm.toContinuousLinearMap (f₁ u),
              ContinuousLinearMap.coeFn_compLpL e₀.toContinuousLinearMap u] with t h1 h2
            rw [h1, h2]
            exact e₀.symm_apply_apply ((u : ℝ → E) t)
          right_inv := fun u => by
            refine Lp.ext ?_
            filter_upwards [ContinuousLinearMap.coeFn_compLpL e₀.toContinuousLinearMap (f₂ u),
              ContinuousLinearMap.coeFn_compLpL e₀.symm.toContinuousLinearMap u] with t h1 h2
            rw [h1, h2]
            exact e₀.apply_symm_apply ((u : ℝ → H) t) }
      continuous_toFun := f₁.continuous
      continuous_invFun := f₂.continuous }
  have hH_surj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (L2Unit H)) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hE_surj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (L2Unit E)) :=
    (ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff e).mpr hH_surj
  exact TauCeti.isCompact_toWeakSpace_closedBall hE_surj 0 R

private theorem isCompact_toWeakSpace_closedBall_subspaceL2
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (X₁ : Submodule ℝ X) [FiniteDimensional ℝ X₁] (R : ℝ) :
    IsCompact (toWeakSpace ℝ (L2Unit X) ''
      (subspaceL2 X₁ ∩ Metric.closedBall (0 : L2Unit X) R)) := by
  rw [← image_embedSubspaceL2_closedBall X₁ R]
  have himg : toWeakSpace ℝ (L2Unit X) ''
      (embedSubspaceL2 X₁ '' Metric.closedBall (0 : L2Unit X₁) R) =
      WeakSpace.map (embedSubspaceL2 X₁) ''
        (toWeakSpace ℝ (L2Unit X₁) '' Metric.closedBall (0 : L2Unit X₁) R) := by
    ext w
    simp only [mem_image, exists_exists_and_eq_and]
    rfl
  rw [himg]
  exact (isCompact_toWeakSpace_closedBall_finiteDimensional X₁ R).image
    (WeakSpace.map (embedSubspaceL2 X₁)).continuous

private noncomputable def volterraBCF
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : L2Unit E) :
    Icc (0 : ℝ) 1 →ᵇ E :=
  BoundedContinuousFunction.mkOfCompact
    ⟨(Icc (0 : ℝ) 1).domRestrict (volterraPt u), (continuousOn_volterraPt u).domRestrict⟩

private noncomputable def bcfToL2Unit
    {E : Type*} [NormedAddCommGroup E] (g : Icc (0 : ℝ) 1 →ᵇ E) :
    L2Unit E := by
  classical
  let f : ℝ → E := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then g ⟨t, ht⟩ else 0
  have hcont : ContinuousOn f (Ioc (0 : ℝ) 1) := by
    have hcont_Icc : ContinuousOn f (Icc (0 : ℝ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hrestr : (Icc (0 : ℝ) 1).domRestrict f = g := by
        ext t
        simp only [domRestrict_apply, f, t.2, ↓reduceDIte]
      rw [hrestr]
      exact g.continuous
    exact hcont_Icc.mono Ioc_subset_Icc_self
  have haes : AEStronglyMeasurable f unitIntervalMeasure :=
    hcont.aestronglyMeasurable measurableSet_Ioc
  have hmemLp : MemLp f 2 unitIntervalMeasure := by
    refine MemLp.of_bound haes ‖g‖ ?_
    change ∀ᵐ t ∂volume.restrict (Ioc 0 1), ‖f t‖ ≤ ‖g‖
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    simp only [f, ht', ↓reduceDIte]
    exact g.norm_coe_le_norm ⟨t, ht'⟩
  exact hmemLp.toLp f

private theorem bcfToL2Unit_ae_eq
    {E : Type*} [NormedAddCommGroup E] (g : Icc (0 : ℝ) 1 →ᵇ E) :
    (bcfToL2Unit g : ℝ → E) =ᵐ[unitIntervalMeasure]
      fun t => if ht : t ∈ Icc (0 : ℝ) 1 then g ⟨t, ht⟩ else 0 := by
  classical
  unfold bcfToL2Unit
  exact MemLp.coeFn_toLp _

private theorem continuous_bcfToL2Unit
    {E : Type*} [NormedAddCommGroup E] :
    Continuous (bcfToL2Unit : (Icc (0 : ℝ) 1 →ᵇ E) → L2Unit E) := by
  classical
  refine LipschitzWith.continuous (K := 1) ?_
  rw [lipschitzWith_iff_dist_le_mul]
  intro g₁ g₂
  simp only [NNReal.coe_one, one_mul]
  rw [dist_eq_norm, Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal dist_nonneg ?_
  let f₁ : ℝ → E := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then g₁ ⟨t, ht⟩ else 0
  let f₂ : ℝ → E := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then g₂ ⟨t, ht⟩ else 0
  have hsub_ae : ((bcfToL2Unit g₁ - bcfToL2Unit g₂ : L2Unit E) : ℝ → E) =ᵐ[unitIntervalMeasure]
      f₁ - f₂ := by
    filter_upwards [Lp.coeFn_sub (bcfToL2Unit g₁) (bcfToL2Unit g₂),
      bcfToL2Unit_ae_eq g₁, bcfToL2Unit_ae_eq g₂] with t hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, Pi.sub_apply]
  have hbound : eLpNorm (f₁ - f₂) 2 unitIntervalMeasure ≤
      eLpNorm (fun _ : ℝ => dist g₁ g₂) 2 unitIntervalMeasure := by
    refine eLpNorm_mono_ae ((Lp.memLp (bcfToL2Unit g₁ - bcfToL2Unit g₂)).aestronglyMeasurable.congr
      hsub_ae) ?_
    change ∀ᵐ t ∂volume.restrict (Ioc 0 1), ‖(f₁ - f₂) t‖ ≤ ‖dist g₁ g₂‖
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    simp only [Pi.sub_apply, f₁, f₂, ht', ↓reduceDIte, Real.norm_of_nonneg dist_nonneg]
    rw [← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist (⟨t, ht'⟩ : Icc (0 : ℝ) 1)
  have hμ_ne : unitIntervalMeasure ≠ 0 := by
    intro h
    have := congr_arg (fun m => m univ) h
    simp at this
  calc eLpNorm ((bcfToL2Unit g₁ - bcfToL2Unit g₂ : L2Unit E) : ℝ → E) 2 unitIntervalMeasure
      = eLpNorm (f₁ - f₂) 2 unitIntervalMeasure := eLpNorm_congr_ae hsub_ae
    _ ≤ eLpNorm (fun _ : ℝ => dist g₁ g₂) 2 unitIntervalMeasure := hbound
    _ = ‖dist g₁ g₂‖ₑ := by
        rw [eLpNorm_const (dist g₁ g₂) (by norm_num) hμ_ne, unitIntervalMeasure_univ]
        simp
    _ = ENNReal.ofReal (dist g₁ g₂) := by rw [← ofReal_norm, Real.norm_of_nonneg dist_nonneg]

private theorem bcfToL2Unit_volterraBCF
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : L2Unit E) :
    bcfToL2Unit (volterraBCF u) = volterraOp u := by
  classical
  refine Lp.ext ?_
  filter_upwards [bcfToL2Unit_ae_eq (volterraBCF u), volterraOp_ae_eq u,
    ae_restrict_mem measurableSet_Ioc] with t h1 h2 hIoc
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hIoc
  rw [h1, h2]
  simp [ht', volterraBCF, BoundedContinuousFunction.mkOfCompact_apply]

private theorem isCompact_volterraOp_closedBall_finiteDimensional
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (R : ℝ) :
    IsCompact (volterraOp '' Metric.closedBall (0 : L2Unit E) R) := by
  let B : Set (L2Unit E) := Metric.closedBall (0 : L2Unit E) R
  let A : Set (Icc (0 : ℝ) 1 →ᵇ E) := volterraBCF '' B
  let M : ℝ := max R 0
  have hA_comp : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : E) M)
      (isCompact_closedBall 0 M) A ?_ ?_
    · rintro _ t ⟨u, huB, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at huB ⊢
      simp only [volterraBCF, BoundedContinuousFunction.mkOfCompact_apply]
      exact (norm_volterraPt_le u t.2.1 t.2.2).trans (huB.trans (le_max_left R 0))
    · refine UniformEquicontinuous.equicontinuous ?_
      rw [Metric.uniformEquicontinuous_iff]
      intro ε hε
      have hM1 : 0 < M + 1 := add_pos_of_nonneg_of_pos (le_max_right R 0) zero_lt_one
      refine ⟨(ε / (M + 1)) ^ 2, sq_pos_of_pos (div_pos hε hM1), ?_⟩
      rintro t₁ t₂ hdist ⟨_, ⟨u, huB, rfl⟩⟩
      rw [Metric.mem_closedBall, dist_zero_right] at huB
      have hu_lt : ‖u‖ < M + 1 :=
        lt_of_le_of_lt (huB.trans (le_max_left R 0)) (lt_add_one M)
      rw [Subtype.dist_eq, Real.dist_eq] at hdist
      have hr : |t₁.1 - t₂.1| ^ ((1 : ℝ) / 2) < ε / (M + 1) := by
        have h1 : |t₁.1 - t₂.1| ^ ((1 : ℝ) / 2) < ((ε / (M + 1)) ^ 2) ^ ((1 : ℝ) / 2) :=
          Real.rpow_lt_rpow (abs_nonneg _) hdist (by norm_num)
        rwa [← Real.rpow_natCast (ε / (M + 1)) 2, ← Real.rpow_mul (div_nonneg hε.le hM1.le),
          Nat.cast_ofNat, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] at h1
      rw [dist_eq_norm]
      simp only [volterraBCF, BoundedContinuousFunction.mkOfCompact_apply]
      calc ‖volterraPt u t₁.1 - volterraPt u t₂.1‖
          ≤ |t₁.1 - t₂.1| ^ ((1 : ℝ) / 2) * ‖u‖ :=
            norm_volterraPt_sub_le u t₂.2.1 t₂.2.2 t₁.2.1 t₁.2.2
        _ ≤ |t₁.1 - t₂.1| ^ ((1 : ℝ) / 2) * (M + 1) :=
            mul_le_mul_of_nonneg_left hu_lt.le (Real.rpow_nonneg (abs_nonneg _) _)
        _ < (ε / (M + 1)) * (M + 1) := (mul_lt_mul_iff_left₀ hM1).mpr hr
        _ = ε := div_mul_cancel₀ ε hM1.ne'
  have hclosed : IsClosed (volterraOp '' B) := by
    refine IsSeqClosed.isClosed fun w w₀ hw_mem hw_lim => ?_
    choose u huB huw using hw_mem
    have hw_seq : IsSeqCompact (toWeakSpace ℝ (L2Unit E) '' B) :=
      TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp
        (isCompact_toWeakSpace_closedBall_finiteDimensional E R)
    obtain ⟨_, ⟨u₀, hu₀B, rfl⟩, φ, hφ_mono, hφ_conv⟩ :=
      hw_seq (fun n => mem_image_of_mem _ (huB n))
    have hn_sub : Tendsto (fun k => volterraOp (u (φ k))) atTop (nhds w₀) := by
      have h1 := hw_lim.comp hφ_mono.tendsto_atTop
      simpa [Function.comp_def, huw] using h1
    have hw₀_eq : w₀ = volterraOp u₀ := volterraOp_seqWeakToNormClosed hφ_conv hn_sub
    exact ⟨u₀, hu₀B, hw₀_eq.symm⟩
  have himg : volterraOp '' B = bcfToL2Unit '' A := by
    ext v
    simp only [A, mem_image, exists_exists_and_eq_and, bcfToL2Unit_volterraBCF]
  refine (hA_comp.image continuous_bcfToL2Unit).of_isClosed_subset hclosed ?_
  rw [himg]
  exact image_mono subset_closure

private theorem volterraOp_embedSubspaceL2
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (X₁ : Submodule ℝ X) [FiniteDimensional ℝ X₁] (u : L2Unit X₁) :
    volterraOp (embedSubspaceL2 X₁ u) = embedSubspaceL2 X₁ (volterraOp u) := by
  refine Lp.ext ?_
  filter_upwards [volterraOp_ae_eq (embedSubspaceL2 X₁ u),
    embedSubspaceL2_ae_eq X₁ (volterraOp u), volterraOp_ae_eq u,
    ae_restrict_mem measurableSet_Ioc] with t h1 h2 h3 hIoc
  rw [h1, h2, h3, volterraPt_def, volterraPt_def,
    intervalIntegral.integral_of_le hIoc.1.le, intervalIntegral.integral_of_le hIoc.1.le]
  have hae : (embedSubspaceL2 X₁ u : ℝ → X) =ᵐ[volume.restrict (Ioc 0 t)]
      fun s => X₁.subtypeL ((u : ℝ → X₁) s) :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right hIoc.2) le_rfl)
      (embedSubspaceL2_ae_eq X₁ u)
  rw [integral_congr_ae hae]
  have hint : IntegrableOn (u : ℝ → X₁) (Ioc 0 t) volume :=
    (integrableOn_Ioc_of_mem_L2Unit u).mono_set (Ioc_subset_Ioc_right hIoc.2)
  exact X₁.subtypeL.integral_comp_comm hint

private theorem isCompact_volterraOp_closedBall_subspaceL2
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (X₁ : Submodule ℝ X) [FiniteDimensional ℝ X₁] (R : ℝ) :
    IsCompact (volterraOp '' (subspaceL2 X₁ ∩ Metric.closedBall (0 : L2Unit X) R)) := by
  rw [← image_embedSubspaceL2_closedBall X₁ R]
  have himg : volterraOp '' (embedSubspaceL2 X₁ '' Metric.closedBall (0 : L2Unit X₁) R) =
      embedSubspaceL2 X₁ '' (volterraOp '' Metric.closedBall (0 : L2Unit X₁) R) := by
    ext v
    simp only [mem_image, exists_exists_and_eq_and, volterraOp_embedSubspaceL2]
  rw [himg]
  exact (isCompact_volterraOp_closedBall_finiteDimensional X₁ R).image
    (embedSubspaceL2 X₁).continuous

/-- **Sequential `τ`-compactness of finite-dimensional subspace balls** (,
second part): If `X₁ ⊆ X` is a finite-dimensional linear subspace, then for every `R : ℝ`, the
closed ball `L²([0, 1], X₁) ∩ Metric.closedBall 0 R` is sequentially `τ`-compact in
`L²([0, 1], X)`. -/
theorem isSeqCompact_tauTopology_closedBall_subspaceL2
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (X₁ : Submodule ℝ X) [FiniteDimensional ℝ X₁] (R : ℝ) :
    @IsSeqCompact _ (tauTopology X) (subspaceL2 X₁ ∩ Metric.closedBall (0 : L2Unit X) R) :=
  isSeqCompact_tauTopology_iff.mpr
    ⟨isCompact_toWeakSpace_closedBall_subspaceL2 X₁ R,
      isCompact_volterraOp_closedBall_subspaceL2 X₁ R⟩

end FiniteDimSubspaceBallCompactness

end Papers.arxiv_2606_09053
