module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ceren Özden, Arran Fernandez,
   "Unique axiomatisation of fractional integral operators on the real line",
   arXiv:2608.00021 (v1), https://arxiv.org/abs/2608.00021. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2608_00021.DistributionUniqueness
public import Papers.arxiv_2608_00021.LeftSupportedFractional

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Explicit Counterexamples for Source Discrepancies (`arXiv:2608.00021v1`)

This module constructs compiling, genuine-carrier counterexamples under standard Lean axioms for
each compiled mathematical inaccuracy identified in `arXiv:2608.00021v1` and documented in
`README.md#formalization-notes`:

1. **Erratum 1 (Section 5, `\label{Prop:continuity}`, `\label{Thm:stepdense}`,
   `\label{Thm:Lploc}`)**: under the compact-seminorm `{q_K}`-subspace topology inherited from
   $L^p_{\mathrm{loc}}(\mathbb{R})$ or $C^k(\mathbb{R})$, neither
   $L^p_{\mathrm{loc}, +}(\mathbb{R})$ nor $C^k_+(\mathbb{R})$ is complete
   (`not_completeSpace_leftSupportedLocallyLp_subspace`,
   `not_completeSpace_leftSupportedContDiff_subspace`), $I^1_{-\infty} = R_{h_1}$ is discontinuous
   (`not_continuous_rlNegInftyLocallyLp_subspace`, `not_continuous_rlNegInftyContDiff_subspace`),
   the kernel assignment $g \mapsto R_g$ is discontinuous
   (`not_continuous_convOpLocallyLp_subspace`, `not_continuous_convOpContDiff_subspace`), and no
   finite step function satisfies the uniform approximation bound $\forall K, \|f - s\|_{L^1(K)} <
   1/2$ for $f = \mathbf{1}_{[0, \infty)}$
   (`not_exists_isFiniteStepFunction_forall_compactSeminorm_lt`).
2. **Erratum 2 (Section 5, Remark `(iii*)` and `\label{lem:root_without_assuming_Rg}`)**:
   no left-supported function is strictly positive almost everywhere on $\mathbb{R}$
   (`not_exists_leftSupportedLocallyLp_pos_ae`, `not_exists_leftSupportedContDiff_pos_ae`), and
   the Heaviside kernel $h_1$ does not lie in $C^k_+(\mathbb{R})$ for any $k \in \mathbb{N}$
   (`not_exists_leftSupportedContDiff_ae_eq_rlKernel_one`), so $T(h_1)$ is undefined on
   $C^k_+(\mathbb{R})$.
3. **Erratum 3 (Section 6, `\label{Thm:D'}`)**: $L^1_{\mathrm{loc}}(\mathbb{R}) \not\subseteq
   \mathcal{D}'_+(\mathbb{R})$ (`not_exists_dsupport_const_one_subset_Ici`), no left-supported
   function is strictly positive a.e. (`not_exists_ae_zero_Iio_and_pos_ae`), and without
   test-function positivity $\varphi \ge 0$ the twisted family $J_\alpha = e^{2\pi i \alpha}
   I^\alpha_{-\infty}$ refutes both the deduction in the proof at $\alpha = 1/2$ on real test
   functions and uniqueness on $\mathbb{C}$-valued test functions
   (`twistedRlDistOp_counterexample`).

## Source correspondence

- `README.md#formalization-notes` (Errata 1, 2, and 3 on `arXiv:2608.00021v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00021

open ContinuousLinearMap Distribution Filter Function MeasureTheory Set TopologicalSpace
open scoped CompactConvergenceCLM ComplexOrder ContDiff Convolution Distributions ENNReal NNReal
  Pointwise Topology Uniformity

/-! ### Erratum 1: `{q_K}`-Subspace Incompleteness, Discontinuity of Convolution,
and Uniform Step-Function Bound -/

private theorem memLp_indicator_const (p : ℝ≥0∞) {S : Set ℝ} (hS : MeasurableSet S)
    (K : Compacts ℝ) :
    MemLp (S.indicator (1 : ℝ → ℂ)) p (volume.restrict (K : Set ℝ)) := by
  have : IsFiniteMeasure (volume.restrict (K : Set ℝ)) :=
    ⟨by simpa using K.isCompact.measure_lt_top⟩
  exact MemLp.indicator hS.nullMeasurableSet (memLp_const 1)

private def constOneLocallyLp (p : ℝ≥0∞) : LocallyLp p :=
  LocallyLp.ofMemLp (fun _ : ℝ ↦ (1 : ℂ)) fun K ↦ by
    have : IsFiniteMeasure (volume.restrict (K : Set ℝ)) :=
      ⟨by simpa using K.isCompact.measure_lt_top⟩
    exact memLp_const 1

private theorem coeFn_constOneLocallyLp (p : ℝ≥0∞) :
    (constOneLocallyLp p : ℝ → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
  unfold constOneLocallyLp
  exact LocallyLp.coeFn_ofMemLp _ _

private def iciOneLeftSupported (p : ℝ≥0∞) (a : ℝ) : LeftSupportedLocallyLp p :=
  ⟨LocallyLp.ofMemLp ((Ici a).indicator (1 : ℝ → ℂ)) (memLp_indicator_const p measurableSet_Ici),
    ⟨a, by
      filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_ofMemLp ((Ici a).indicator 1)
          (memLp_indicator_const p measurableSet_Ici)),
        ae_restrict_mem measurableSet_Iio] with x hx hxa
      refine hx.trans ?_
      exact indicator_of_notMem (fun h ↦ not_le.mpr (mem_Iio.mp hxa) h) _⟩⟩

private theorem coeFn_iciOneLeftSupported (p : ℝ≥0∞) (a : ℝ) :
    (iciOneLeftSupported p a : ℝ → ℂ) =ᵐ[volume] (Ici a).indicator 1 := by
  unfold iciOneLeftSupported
  change (LocallyLp.ofMemLp ((Ici a).indicator (1 : ℝ → ℂ))
      (memLp_indicator_const p measurableSet_Ici) : ℝ → ℂ) =ᵐ[volume]
    (Ici a).indicator 1
  exact LocallyLp.coeFn_ofMemLp _ _

private theorem tendsto_of_complete_comap {X Y : Type*} [uY : UniformSpace Y] (φ : X → Y)
    {f : ℕ → X} {L₀ : Y} (hlim : Tendsto (fun n ↦ φ (f n)) atTop (𝓝 L₀))
    (hcomp : @CompleteSpace X (UniformSpace.comap φ uY)) :
    ∃ L : X, Tendsto (fun n ↦ φ (f n)) atTop (𝓝 (φ L)) := by
  let _ : UniformSpace X := UniformSpace.comap φ uY
  have hcau : CauchySeq f := by
    rw [cauchySeq_iff]
    intro s hs
    rw [uniformity_comap, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨N, hN⟩ := cauchySeq_iff.mp hlim.cauchySeq t ht
    exact ⟨N, fun m hm n hn ↦ hts (hN m hm n hn)⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  have hL' : @Tendsto ℕ X f atTop
      (@nhds _ (TopologicalSpace.induced φ uY.toTopologicalSpace) L) := hL
  rw [nhds_induced, tendsto_comap_iff] at hL'
  exact ⟨L, hL'⟩

/-- **Erratum 1a (`\label{Sec:Lploc}`, `\label{Thm:Lploc}`)**: endowed with the `{q_K}`-subspace
uniformity inherited from `LocallyLp p` ($1 \le p \le \infty$), `LeftSupportedLocallyLp p` is
not complete. -/
theorem not_completeSpace_leftSupportedLocallyLp_subspace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ @CompleteSpace (LeftSupportedLocallyLp p)
      (UniformSpace.comap LeftSupportedLocallyLp.toLocallyLp inferInstance) := by
  intro hcomp
  let f : ℕ → LeftSupportedLocallyLp p := fun n ↦ iciOneLeftSupported p (-(n : ℝ))
  have hlim : Tendsto (fun n ↦ (f n).toLocallyLp) atTop (𝓝 (constOneLocallyLp p)) := by
    rw [(LocallyLp.withSeminorms_exhaustionSeminorm p).tendsto_nhds]
    intro N ε hε
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have h0 : LocallyLp.exhaustionSeminorm p N ((f n).toLocallyLp - constOneLocallyLp p) = 0 := by
      have hae : (((f n).toLocallyLp - constOneLocallyLp p : LocallyLp p) : ℝ → ℂ) =ᵐ[
          volume.restrict (Icc (-(N : ℝ)) N)] 0 := by
        filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_sub _ _),
          ae_restrict_of_ae (coeFn_iciOneLeftSupported p (-(n : ℝ))),
          ae_restrict_of_ae (coeFn_constOneLocallyLp p),
          ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 hx
        rw [h1, Pi.sub_apply]
        change (iciOneLeftSupported p (-(n : ℝ)) : ℝ → ℂ) x - (constOneLocallyLp p : ℝ → ℂ) x = 0
        rw [h2, h3]
        have hxI : x ∈ Ici (-(n : ℝ)) := by
          have hNn : -(n : ℝ) ≤ -(N : ℝ) := neg_le_neg (by exact_mod_cast hn)
          exact hNn.trans hx.1
        rw [indicator_of_mem hxI, Pi.one_apply, sub_self]
      rw [LocallyLp.exhaustionSeminorm_apply, eLpNorm_congr_ae hae, eLpNorm_zero,
        ENNReal.toReal_zero]
    linarith
  obtain ⟨L, hL_loc⟩ := tendsto_of_complete_comap LeftSupportedLocallyLp.toLocallyLp hlim hcomp
  have hLeq : L.toLocallyLp = constOneLocallyLp p := tendsto_nhds_unique hL_loc hlim
  obtain ⟨a, ha⟩ := L.ae_eq_zero_Iio
  have ha1 : (fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[volume.restrict (Iio a)] 0 := by
    have hLcoe : (L.toLocallyLp : ℝ → ℂ) =ᵐ[volume] fun _ : ℝ ↦ (1 : ℂ) := by
      rw [hLeq]; exact coeFn_constOneLocallyLp p
    filter_upwards [ae_restrict_of_ae hLcoe, ha] with x hx1 hx2
    exact hx1.symm.trans hx2
  have hIoo : volume (Ioo (a - 1) a) = 0 := by
    have h1 : ∀ᵐ x ∂volume.restrict (Ioo (a - 1) a), (1 : ℂ) ≠ 0 :=
      Eventually.of_forall fun _ ↦ one_ne_zero
    have h0 : ∀ᵐ x ∂volume.restrict (Ioo (a - 1) a), (1 : ℂ) = 0 :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Iio_self ha1
    have hfalse : ∀ᵐ x ∂volume.restrict (Ioo (a - 1) a), False :=
      (h1.and h0).mono fun _ h ↦ h.1 h.2
    simpa using ae_iff.mp hfalse
  rw [Real.volume_Ioo, sub_sub_cancel] at hIoo
  norm_num at hIoo

private def constOneContDiffSpace (k : ℕ) : ContDiffSpace k :=
  ⟨fun _ ↦ (1 : ℂ), contDiff_const⟩

private lemma constOneContDiffSpace_apply (k : ℕ) (x : ℝ) : constOneContDiffSpace k x = 1 := by
  unfold constOneContDiffSpace; rfl

private def smoothCutoffContDiff (k n : ℕ) : LeftSupportedContDiff k :=
  ⟨⟨fun x : ℝ ↦ (Real.smoothTransition (x + (n : ℝ) + 1) : ℂ),
      Complex.ofRealCLM.contDiff.comp
        (Real.smoothTransition.contDiff.comp
          ((contDiff_id.add contDiff_const).add contDiff_const))⟩,
    ⟨-(n : ℝ) - 1, fun x hx ↦ by
      have hle : x + (n : ℝ) + 1 ≤ 0 := by linarith
      change ((Real.smoothTransition (x + (n : ℝ) + 1) : ℝ) : ℂ) = 0
      rw [Real.smoothTransition.zero_of_nonpos hle, Complex.ofReal_zero]⟩⟩

private lemma smoothCutoffContDiff_apply (k n : ℕ) (x : ℝ) :
    smoothCutoffContDiff k n x = (Real.smoothTransition (x + (n : ℝ) + 1) : ℂ) := by
  unfold smoothCutoffContDiff; rfl

/-- **Erratum 1b (`\label{Sec:Lploc}`, `\label{Thm:Lploc}`)**: endowed with the `{q_K}`-subspace
uniformity inherited from `ContDiffSpace k`, `LeftSupportedContDiff k` is not complete. -/
theorem not_completeSpace_leftSupportedContDiff_subspace (k : ℕ) :
    ¬ @CompleteSpace (LeftSupportedContDiff k)
      (UniformSpace.comap LeftSupportedContDiff.toContDiffSpace inferInstance) := by
  intro hcomp
  let f : ℕ → LeftSupportedContDiff k := fun n ↦ smoothCutoffContDiff k n
  have hlim : Tendsto (fun n ↦ (f n).toContDiffSpace) atTop (𝓝 (constOneContDiffSpace k)) := by
    rw [(ContDiffSpace.withSeminorms_exhaustionSeminorm k).tendsto_nhds]
    intro N ε hε
    rw [Filter.eventually_atTop]
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    have h0 : ContDiffSpace.exhaustionSeminorm k N
        ((f n).toContDiffSpace - constOneContDiffSpace k) = 0 := by
      have heq_nhds : ∀ x ∈ Icc (-(N : ℝ)) N,
          ⇑((f n).toContDiffSpace - constOneContDiffSpace k) =ᶠ[𝓝 x] 0 := fun x hx ↦ by
        have hx_gt : -((N : ℝ) + 1 / 2) < x := by linarith [(mem_Icc.mp hx).1]
        filter_upwards [Ioi_mem_nhds hx_gt] with y hy
        have hy_ge : (1 : ℝ) ≤ y + (n : ℝ) + 1 := by
          have hnR : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
          linarith [mem_Ioi.mp hy]
        have hfy : (f n).toContDiffSpace y = (Real.smoothTransition (y + (n : ℝ) + 1) : ℂ) :=
          smoothCutoffContDiff_apply k n y
        have h1y : (constOneContDiffSpace k) y = 1 := constOneContDiffSpace_apply k y
        change ((f n).toContDiffSpace - constOneContDiffSpace k) y = 0
        rw [ContDiffSpace.sub_apply, hfy, h1y, Real.smoothTransition.one_of_one_le hy_ge,
          Complex.ofReal_one, sub_self]
      rw [ContDiffSpace.exhaustionSeminorm_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have himg : (fun x ↦ ‖iteratedDeriv j
            ((f n).toContDiffSpace - constOneContDiffSpace k) x‖) '' Icc (-(N : ℝ)) N =
          {0} := by
        ext r; simp only [mem_image, mem_singleton_iff]
        refine ⟨?_, fun hr ↦ ⟨0, ⟨by linarith, Nat.cast_nonneg N⟩, by
          have hder := (heq_nhds 0 ⟨by linarith, Nat.cast_nonneg N⟩).iteratedDeriv_eq
          change ‖iteratedDeriv j ((f n).toContDiffSpace - constOneContDiffSpace k) 0‖ = r
          rw [hder, iteratedDeriv_const_zero, norm_zero, hr]⟩⟩
        rintro ⟨x, hx, rfl⟩
        have hder := (heq_nhds x hx).iteratedDeriv_eq
        change ‖iteratedDeriv j ((f n).toContDiffSpace - constOneContDiffSpace k) x‖ = 0
        rw [hder, iteratedDeriv_const_zero, norm_zero]
      rw [himg, csSup_singleton]
    linarith
  obtain ⟨L, hL_cd⟩ := tendsto_of_complete_comap LeftSupportedContDiff.toContDiffSpace hlim hcomp
  have hLeq : L.toContDiffSpace = constOneContDiffSpace k := tendsto_nhds_unique hL_cd hlim
  obtain ⟨a, ha⟩ := L.eq_zero_of_lt
  have h0 : L (a - 1) = 0 := ha (a - 1) (by linarith)
  have h1 : L (a - 1) = 1 :=
    (congrArg (fun u : ContDiffSpace k ↦ u (a - 1)) hLeq).trans
      (constOneContDiffSpace_apply k (a - 1))
  exact one_ne_zero (h1.symm.trans h0)

private def slidingStep (p : ℝ≥0∞) (n : ℕ) : LeftSupportedLocallyLp p :=
  ofFiniteStepFunction p ((Ioo (-(n : ℝ) - 1) (-(n : ℝ))).indicator 1)
    (Distribution.IsFiniteStepFunction.indicator_Ioo (by linarith))

private theorem coeFn_slidingStep (p : ℝ≥0∞) (n : ℕ) :
    (slidingStep p n : ℝ → ℂ) =ᵐ[volume] (Ioo (-(n : ℝ) - 1) (-(n : ℝ))).indicator 1 := by
  unfold slidingStep
  exact coeFn_ofFiniteStepFunction p _ _

private theorem tendsto_slidingStep_subspace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    @Tendsto ℕ (LeftSupportedLocallyLp p) (slidingStep p) atTop
      (@nhds _ (TopologicalSpace.induced LeftSupportedLocallyLp.toLocallyLp inferInstance) 0) := by
  rw [nhds_induced, tendsto_comap_iff]
  change Tendsto (fun n ↦ (slidingStep p n).toLocallyLp) atTop (𝓝 0)
  rw [(LocallyLp.withSeminorms_exhaustionSeminorm p).tendsto_nhds]
  intro N ε hε
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have h0 : LocallyLp.exhaustionSeminorm p N ((slidingStep p n).toLocallyLp - 0) = 0 := by
    have hae : (((slidingStep p n).toLocallyLp : LocallyLp p) : ℝ → ℂ) =ᵐ[
        volume.restrict (Icc (-(N : ℝ)) N)] 0 := by
      filter_upwards [ae_restrict_of_ae (coeFn_slidingStep p n),
        ae_restrict_mem measurableSet_Icc] with x hx hxIcc
      refine hx.trans ?_
      refine indicator_of_notMem (fun hxIoo ↦ ?_) _
      have hnR : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [hxIoo.2, hxIcc.1]
    rw [sub_zero, LocallyLp.exhaustionSeminorm_apply, eLpNorm_congr_ae hae, eLpNorm_zero,
      ENNReal.toReal_zero]
  linarith

private theorem compactSeminorm_Icc_one_of_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ℝ} (_hab : a < b)
    (hba : b - a = 1) (f : LeftSupportedLocallyLp p)
    (hf : (f : ℝ → ℂ) =ᵐ[volume.restrict (Icc a b)] fun _ ↦ (1 : ℂ)) :
    LeftSupportedLocallyLp.compactSeminorm p ⟨Icc a b, isCompact_Icc⟩ f = 1 := by
  rw [LeftSupportedLocallyLp.compactSeminorm_def, LocallyLp.compactSeminorm_apply]
  have hae : ((f.toLocallyLp : LocallyLp p) : ℝ → ℂ) =ᵐ[volume.restrict (Icc a b)]
      fun _ ↦ (1 : ℂ) := hf
  have hnorm : eLpNorm (f.toLocallyLp : ℝ → ℂ) p (volume.restrict (Icc a b)) =
      eLpNorm (fun _ : ℝ ↦ (1 : ℂ)) p (volume.restrict (Icc a b)) := eLpNorm_congr_ae hae
  dsimp only [Compacts.coe_mk]
  rw [hnorm]
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))
  rw [eLpNorm_const (1 : ℂ) hp0 (by simp [Real.volume_Icc, hba])]
  simp [Real.volume_Icc, hba]

/-- **Erratum 1c (`\label{Prop:continuity}`)**: $I^1_{-\infty} = R_{h_1}$ is discontinuous in the
`{q_K}`-subspace topology on `LeftSupportedLocallyLp p` ($1 \le p \le \infty$). -/
theorem not_continuous_rlNegInftyLocallyLp_subspace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ @Continuous (LeftSupportedLocallyLp p) (LeftSupportedLocallyLp p)
      (TopologicalSpace.induced LeftSupportedLocallyLp.toLocallyLp inferInstance)
      (TopologicalSpace.induced LeftSupportedLocallyLp.toLocallyLp inferInstance)
      (rlNegInftyLocallyLp p 1 zero_lt_one) := by
  let tSub := TopologicalSpace.induced (LeftSupportedLocallyLp.toLocallyLp (p := p)) inferInstance
  intro hcont
  have hlim : @Tendsto ℕ (LeftSupportedLocallyLp p)
      (fun n ↦ rlNegInftyLocallyLp p 1 zero_lt_one (slidingStep p n)) atTop (@nhds _ tSub 0) := by
    have h0 : rlNegInftyLocallyLp p 1 zero_lt_one 0 = 0 := map_zero _
    have hcont0 := (@continuous_iff_continuousAt (LeftSupportedLocallyLp p)
      (LeftSupportedLocallyLp p) tSub tSub _).mp hcont 0
    change @Tendsto _ _ _ (@nhds _ tSub 0) (@nhds _ tSub _) at hcont0
    rw [h0] at hcont0
    exact hcont0.comp (tendsto_slidingStep_subspace p)
  have hlim_loc : Tendsto
      (fun n ↦ (rlNegInftyLocallyLp p 1 zero_lt_one (slidingStep p n)).toLocallyLp)
      atTop (𝓝 (0 : LocallyLp p)) := by
    rw [nhds_induced, tendsto_comap_iff] at hlim; exact hlim
  have hnorm_lim := (((LocallyLp.withSeminorms_compactSeminorm p).continuous_seminorm
    ⟨Icc 0 1, isCompact_Icc⟩).tendsto 0).comp hlim_loc
  rw [map_zero] at hnorm_lim
  have hnorm_eq : ∀ n : ℕ, LocallyLp.compactSeminorm p ⟨Icc 0 1, isCompact_Icc⟩
      (rlNegInftyLocallyLp p 1 zero_lt_one (slidingStep p n)).toLocallyLp = 1 := fun n ↦ by
    have hae_one : (rlNegInftyLocallyLp p 1 zero_lt_one (slidingStep p n) : ℝ → ℂ) =ᵐ[
        volume.restrict (Icc 0 1)] fun _ ↦ (1 : ℂ) := by
      filter_upwards [ae_restrict_of_ae (rlNegInftyLocallyLp_one_coeFn_ae p (slidingStep p n)),
        ae_restrict_mem measurableSet_Icc] with x hx hxIcc
      rw [hx]
      have hcoe : (slidingStep p n : ℝ → ℂ) =ᵐ[volume]
          (Ioo (-(n : ℝ) - 1) (-(n : ℝ))).indicator 1 := coeFn_slidingStep p n
      have hcon : ∫ t in Iic x, (slidingStep p n : ℝ → ℂ) t =
          ∫ t in Iic x, (Ioo (-(n : ℝ) - 1) (-(n : ℝ))).indicator (1 : ℝ → ℂ) t :=
        setIntegral_congr_ae measurableSet_Iic (hcoe.mono fun _ h _ ↦ h)
      have hinter : Iic x ∩ Ioo (-(n : ℝ) - 1) (-(n : ℝ)) = Ioo (-(n : ℝ) - 1) (-(n : ℝ)) :=
        inter_eq_right.mpr fun t ht ↦ mem_Iic.mpr (ht.2.le.trans (by linarith [hxIcc.1]))
      rw [hcon, ← integral_indicator measurableSet_Iic, indicator_indicator, hinter,
        integral_indicator measurableSet_Ioo]
      simp
    rw [← LeftSupportedLocallyLp.compactSeminorm_def]
    exact compactSeminorm_Icc_one_of_ae_eq zero_lt_one (by norm_num) _ hae_one
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hnorm_lim.congr fun n ↦ hnorm_eq n
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h1)

private def slidingMollifier (k n : ℕ) : LeftSupportedContDiff k :=
  shiftContDiff k (-(n : ℝ) - 2) (causalMollifierContDiff k)

private theorem tendsto_slidingMollifier_subspace (k : ℕ) :
    @Tendsto ℕ (LeftSupportedContDiff k) (slidingMollifier k) atTop
      (@nhds _ (TopologicalSpace.induced LeftSupportedContDiff.toContDiffSpace inferInstance)
        0) := by
  rw [nhds_induced, tendsto_comap_iff]
  change Tendsto (fun n ↦ (slidingMollifier k n).toContDiffSpace) atTop (𝓝 0)
  rw [(ContDiffSpace.withSeminorms_exhaustionSeminorm k).tendsto_nhds]
  intro N ε hε
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have h0 : ContDiffSpace.exhaustionSeminorm k N (slidingMollifier k n).toContDiffSpace = 0 := by
    have heq_nhds : ∀ x ∈ Icc (-(N : ℝ)) N,
        ((slidingMollifier k n).toContDiffSpace : ℝ → ℂ) =ᶠ[𝓝 x] 0 := fun x hx ↦ by
      have hx_gt : -((n : ℝ) + 1) < x := by
        have hnR : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [(mem_Icc.mp hx).1]
      filter_upwards [Ioi_mem_nhds hx_gt] with y hy
      have hy_val : (slidingMollifier k n).toContDiffSpace y =
          (LeftSupported.causalMollifier 0 (y - (-(n : ℝ) - 2)) : ℂ) := by
        change (slidingMollifier k n) y = _
        rw [slidingMollifier, shiftContDiff_apply, causalMollifierContDiff_apply]
      have hnot : y - (-(n : ℝ) - 2) ∉ tsupport (LeftSupported.causalMollifier 0 : ℝ → ℝ) :=
        fun hm ↦ by
          have hle := (LeftSupported.tsupport_causalMollifier_subset 0 hm).2
          linarith [mem_Ioi.mp hy]
      rw [hy_val, image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero]; rfl
    rw [ContDiffSpace.exhaustionSeminorm_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have himg : (fun x ↦ ‖iteratedDeriv j (slidingMollifier k n).toContDiffSpace x‖) ''
        Icc (-(N : ℝ)) N = {0} := by
      ext r; simp only [mem_image, mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ⟨0, ⟨by linarith, Nat.cast_nonneg N⟩, by
        have hder := (heq_nhds 0 ⟨by linarith, Nat.cast_nonneg N⟩).iteratedDeriv_eq
        simp [hder, hr]⟩⟩
      rintro ⟨x, hx, rfl⟩
      rw [(heq_nhds x hx).iteratedDeriv_eq]; simp
    rw [himg, csSup_singleton]
  simpa [sub_zero, h0] using hε

/-- **Erratum 1d (`\label{Prop:continuity}`)**: $I^1_{-\infty} = R_{h_1}$ is discontinuous in the
`{q_K}`-subspace topology on `LeftSupportedContDiff k` ($k \in \mathbb{N}$). -/
theorem not_continuous_rlNegInftyContDiff_subspace (k : ℕ) :
    ¬ @Continuous (LeftSupportedContDiff k) (LeftSupportedContDiff k)
      (TopologicalSpace.induced LeftSupportedContDiff.toContDiffSpace inferInstance)
      (TopologicalSpace.induced LeftSupportedContDiff.toContDiffSpace inferInstance)
      (rlNegInftyContDiff k 1 zero_lt_one) := by
  let tSub :=
    TopologicalSpace.induced (LeftSupportedContDiff.toContDiffSpace (k := k)) inferInstance
  intro hcont
  have hlim : @Tendsto ℕ (LeftSupportedContDiff k)
      (fun n ↦ rlNegInftyContDiff k 1 zero_lt_one (slidingMollifier k n))
      atTop (@nhds _ tSub 0) := by
    have h0 : rlNegInftyContDiff k 1 zero_lt_one 0 = 0 := map_zero _
    have hcont0 := (@continuous_iff_continuousAt (LeftSupportedContDiff k)
      (LeftSupportedContDiff k) tSub tSub _).mp hcont 0
    change @Tendsto _ _ _ (@nhds _ tSub 0) (@nhds _ tSub _) at hcont0
    rw [h0] at hcont0
    exact hcont0.comp (tendsto_slidingMollifier_subspace k)
  have hlim_cd : Tendsto
      (fun n ↦ (rlNegInftyContDiff k 1 zero_lt_one (slidingMollifier k n)).toContDiffSpace)
      atTop (𝓝 (0 : ContDiffSpace k)) := by
    rw [nhds_induced, tendsto_comap_iff] at hlim; exact hlim
  have hsem_lim := (((ContDiffSpace.withSeminorms_compactSeminorm k).continuous_seminorm
    ⟨{0}, isCompact_singleton⟩).tendsto 0).comp hlim_cd
  rw [map_zero] at hsem_lim
  have hge1 : ∀ n : ℕ, 1 ≤ ContDiffSpace.compactSeminorm k ⟨{0}, isCompact_singleton⟩
      (rlNegInftyContDiff k 1 zero_lt_one (slidingMollifier k n)).toContDiffSpace := fun n ↦ by
    have hval0 : rlNegInftyContDiff k 1 zero_lt_one (slidingMollifier k n) 0 = 1 := by
      rw [rlNegInftyContDiff_one_apply]
      have heq_int : ∫ t in Iic (0 : ℝ), (slidingMollifier k n) t =
          ∫ t : ℝ, ((LeftSupported.causalMollifier 0 (t + ((n : ℝ) + 2)) : ℝ) : ℂ) := by
        rw [← integral_indicator measurableSet_Iic]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        have hval_t : (slidingMollifier k n) t =
            (LeftSupported.causalMollifier 0 (t + ((n : ℝ) + 2)) : ℂ) := by
          rw [slidingMollifier, shiftContDiff_apply, causalMollifierContDiff_apply,
            show t - (-(n : ℝ) - 2) = t + ((n : ℝ) + 2) by ring]
        by_cases ht : t ≤ 0
        · rw [indicator_of_mem (mem_Iic.mpr ht), hval_t]
        · have hnot : t + ((n : ℝ) + 2) ∉ tsupport (LeftSupported.causalMollifier 0 : ℝ → ℝ) :=
            fun hm ↦ by
              have hle := (LeftSupported.tsupport_causalMollifier_subset 0 hm).2
              linarith [not_le.mp ht, Nat.cast_nonneg (α := ℝ) n]
          dsimp only
          rw [indicator_of_notMem (mem_Iic.not.mpr ht),
            image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero]
      rw [heq_int, integral_complex_ofReal,
        integral_add_right_eq_self (LeftSupported.causalMollifier 0 : ℝ → ℝ) ((n : ℝ) + 2),
        LeftSupported.causalMollifier_integral 0, Complex.ofReal_one]
    have hle := ContDiffSpace.norm_iteratedDeriv_le_compactSeminorm ⟨{0}, isCompact_singleton⟩
      (rlNegInftyContDiff k 1 zero_lt_one (slidingMollifier k n)).toContDiffSpace
      (Nat.zero_le k) (mem_singleton (0 : ℝ))
    simp only [iteratedDeriv_zero] at hle
    change ‖rlNegInftyContDiff k 1 zero_lt_one (slidingMollifier k n) 0‖ ≤ _ at hle
    simpa [hval0] using hle
  have hle0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hsem_lim
    (Eventually.of_forall hge1)
  linarith

private theorem convOpLocallyLp_slidingStep_eq_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    (convOpLocallyLp p (slidingStep 1 n) (iciOneLeftSupported p 1) : ℝ → ℂ) =ᵐ[
      volume.restrict (Icc 3 4)] fun _ ↦ (1 : ℂ) := by
  filter_upwards
    [ae_restrict_of_ae (coeFn_convLocallyLp p (iciOneLeftSupported p 1) (slidingStep 1 n)),
      ae_restrict_mem measurableSet_Icc] with x hx hxIcc
  rw [convOpLocallyLp_apply, hx, fourierConv_apply]
  have hsub_ae : (fun t : ℝ ↦
      (iciOneLeftSupported p 1 : ℝ → ℂ) (x - t) * (slidingStep 1 n : ℝ → ℂ) t) =ᵐ[
      volume] fun t : ℝ ↦ (Ioo (-(n : ℝ) - 1) (-(n : ℝ))).indicator (1 : ℝ → ℂ) t := by
    have h1 := (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp
      (coeFn_iciOneLeftSupported p 1)
    filter_upwards [h1, coeFn_slidingStep 1 n] with t ht1 ht2
    have ht1' : (iciOneLeftSupported p 1 : ℝ → ℂ) (x - t) = (Ici (1 : ℝ)).indicator 1 (x - t) := ht1
    rw [ht1', ht2]
    by_cases hmem : t ∈ Ioo (-(n : ℝ) - 1) (-(n : ℝ))
    · have hxt : 1 ≤ x - t := by linarith [hxIcc.1, hmem.2, Nat.cast_nonneg (α := ℝ) n]
      rw [indicator_of_mem (mem_Ici.mpr hxt), indicator_of_mem hmem, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hmem, mul_zero]
  rw [integral_congr_ae hsub_ae, integral_indicator measurableSet_Ioo]
  simp

/-- **Erratum 1e (`\label{Prop:continuity}`)**: at a fixed
$f_0 \in L^p_{\mathrm{loc}, +}(\mathbb{R})$, the map $g \mapsto R_g f_0$ is discontinuous in the
`{q_K}`-subspace topology. -/
theorem exists_not_continuous_convOpLocallyLp_apply_subspace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ f₀ : LeftSupportedLocallyLp p,
      ¬ @Continuous (LeftSupportedLocallyLp 1) (LeftSupportedLocallyLp p)
        (TopologicalSpace.induced LeftSupportedLocallyLp.toLocallyLp inferInstance)
        (TopologicalSpace.induced LeftSupportedLocallyLp.toLocallyLp inferInstance)
        (fun g ↦ convOpLocallyLp p g f₀) := by
  refine ⟨iciOneLeftSupported p 1, fun hcont ↦ ?_⟩
  let tSub1 := TopologicalSpace.induced (LeftSupportedLocallyLp.toLocallyLp (p := 1)) inferInstance
  let tSubP := TopologicalSpace.induced (LeftSupportedLocallyLp.toLocallyLp (p := p)) inferInstance
  have hlim : @Tendsto ℕ (LeftSupportedLocallyLp p)
      (fun n ↦ convOpLocallyLp p (slidingStep 1 n) (iciOneLeftSupported p 1)) atTop
      (@nhds _ tSubP 0) := by
    have h0 : convOpLocallyLp p 0 (iciOneLeftSupported p 1) = 0 := by
      have h := convOpLocallyLp_add p 0 0
      simpa using DFunLike.congr_fun h (iciOneLeftSupported p 1)
    have hcont0 := (@continuous_iff_continuousAt (LeftSupportedLocallyLp 1)
      (LeftSupportedLocallyLp p) tSub1 tSubP _).mp hcont 0
    change @Tendsto _ _ _ (@nhds _ tSub1 0) (@nhds _ tSubP _) at hcont0
    dsimp only at hcont0
    rw [h0] at hcont0
    exact hcont0.comp (tendsto_slidingStep_subspace 1)
  have hlim_loc : Tendsto
      (fun n ↦ (convOpLocallyLp p (slidingStep 1 n) (iciOneLeftSupported p 1)).toLocallyLp)
      atTop (𝓝 (0 : LocallyLp p)) := by
    rw [nhds_induced, tendsto_comap_iff] at hlim; exact hlim
  have hnorm_lim := (((LocallyLp.withSeminorms_compactSeminorm p).continuous_seminorm
    ⟨Icc 3 4, isCompact_Icc⟩).tendsto 0).comp hlim_loc
  rw [map_zero] at hnorm_lim
  have hnorm_eq : ∀ n : ℕ, LocallyLp.compactSeminorm p ⟨Icc 3 4, isCompact_Icc⟩
      (convOpLocallyLp p (slidingStep 1 n) (iciOneLeftSupported p 1)).toLocallyLp = 1 := fun n ↦ by
    rw [← LeftSupportedLocallyLp.compactSeminorm_def]
    exact compactSeminorm_Icc_one_of_ae_eq (by norm_num : (3 : ℝ) < 4) (by norm_num) _
      (convOpLocallyLp_slidingStep_eq_one p n)
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hnorm_lim.congr fun n ↦ hnorm_eq n
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h1)

/-- **Erratum 1f (`\label{Prop:continuity}`)**: $g \mapsto R_g$ is discontinuous from
`LeftSupportedLocallyLp 1` equipped with the `{q_K}`-subspace topology into
$\mathcal{L}(L^p_{\mathrm{loc}, +}(\mathbb{R}))$. -/
theorem not_continuous_convOpLocallyLp_subspace (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ @Continuous (LeftSupportedLocallyLp 1)
        (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p)
        (TopologicalSpace.induced LeftSupportedLocallyLp.toLocallyLp inferInstance) inferInstance
        (convOpLocallyLpCLM p) := by
  intro hcont
  obtain ⟨f₀, hnot⟩ := exists_not_continuous_convOpLocallyLp_apply_subspace p
  apply hnot
  have heval : @Continuous (LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p)
      (LeftSupportedLocallyLp p) inferInstance
      (TopologicalSpace.induced LeftSupportedLocallyLp.toLocallyLp inferInstance)
      (fun T ↦ T f₀) :=
    continuous_induced_rng.mpr
      ((LeftSupportedLocallyLp.continuous_toLocallyLp p).comp (continuous_eval_const f₀))
  have hcomp : @Continuous (LeftSupportedLocallyLp 1) (LeftSupportedLocallyLp p)
      (TopologicalSpace.induced LeftSupportedLocallyLp.toLocallyLp inferInstance)
      (TopologicalSpace.induced LeftSupportedLocallyLp.toLocallyLp inferInstance)
      (fun g ↦ convOpLocallyLpCLM p g f₀) :=
    @Continuous.comp _ _ _
      (TopologicalSpace.induced LeftSupportedLocallyLp.toLocallyLp inferInstance)
      inferInstance
      (TopologicalSpace.induced LeftSupportedLocallyLp.toLocallyLp inferInstance)
      _ _ heval hcont
  simpa only [convOpLocallyLpCLM_apply] using hcomp

private def shiftedSmoothCutoff (k : ℕ) : LeftSupportedContDiff k :=
  ⟨⟨fun x : ℝ ↦ (Real.smoothTransition (x - 1) : ℂ),
      Complex.ofRealCLM.contDiff.comp
        (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))⟩,
    ⟨1, fun x hx ↦ by
      have hle : x - 1 ≤ 0 := by linarith
      change ((Real.smoothTransition (x - 1) : ℝ) : ℂ) = 0
      rw [Real.smoothTransition.zero_of_nonpos hle, Complex.ofReal_zero]⟩⟩

private lemma shiftedSmoothCutoff_apply (k : ℕ) (x : ℝ) :
    shiftedSmoothCutoff k x = (Real.smoothTransition (x - 1) : ℂ) := by
  unfold shiftedSmoothCutoff; rfl

/-- **Erratum 1g (`\label{Prop:continuity}`)**: at a fixed $f_0 \in C^k_+(\mathbb{R})$, the map
$g \mapsto R_g f_0$ is discontinuous in the `{q_K}`-subspace topology. -/
theorem exists_not_continuous_convOpContDiff_apply_subspace (k : ℕ) :
    ∃ f₀ : LeftSupportedContDiff k,
      ¬ @Continuous (LeftSupportedLocallyLp 1) (LeftSupportedContDiff k)
        (TopologicalSpace.induced LeftSupportedLocallyLp.toLocallyLp inferInstance)
        (TopologicalSpace.induced LeftSupportedContDiff.toContDiffSpace inferInstance)
        (fun g ↦ convOpContDiff k g f₀) := by
  refine ⟨shiftedSmoothCutoff k, fun hcont ↦ ?_⟩
  let tSub1 := TopologicalSpace.induced (LeftSupportedLocallyLp.toLocallyLp (p := 1)) inferInstance
  let tSubCD :=
    TopologicalSpace.induced (LeftSupportedContDiff.toContDiffSpace (k := k)) inferInstance
  have hlim : @Tendsto ℕ (LeftSupportedContDiff k)
      (fun n ↦ convOpContDiff k (slidingStep 1 n) (shiftedSmoothCutoff k)) atTop
      (@nhds _ tSubCD 0) := by
    have h0 : convOpContDiff k 0 (shiftedSmoothCutoff k) = 0 := by
      have h := convOpContDiff_add k 0 0
      simpa using DFunLike.congr_fun h (shiftedSmoothCutoff k)
    have hcont0 := (@continuous_iff_continuousAt (LeftSupportedLocallyLp 1)
      (LeftSupportedContDiff k) tSub1 tSubCD _).mp hcont 0
    change @Tendsto _ _ _ (@nhds _ tSub1 0) (@nhds _ tSubCD _) at hcont0
    dsimp only at hcont0
    rw [h0] at hcont0
    exact hcont0.comp (tendsto_slidingStep_subspace 1)
  have hlim_cd : Tendsto
      (fun n ↦ (convOpContDiff k (slidingStep 1 n) (shiftedSmoothCutoff k)).toContDiffSpace)
      atTop (𝓝 (0 : ContDiffSpace k)) := by
    rw [nhds_induced, tendsto_comap_iff] at hlim; exact hlim
  have hsem_lim := (((ContDiffSpace.withSeminorms_compactSeminorm k).continuous_seminorm
    ⟨{3}, isCompact_singleton⟩).tendsto 0).comp hlim_cd
  rw [map_zero] at hsem_lim
  have hge1 : ∀ n : ℕ, 1 ≤ ContDiffSpace.compactSeminorm k ⟨{3}, isCompact_singleton⟩
      (convOpContDiff k (slidingStep 1 n) (shiftedSmoothCutoff k)).toContDiffSpace := fun n ↦ by
    have hval3 : convOpContDiff k (slidingStep 1 n) (shiftedSmoothCutoff k) 3 = 1 := by
      rw [convOpContDiff_apply, convContDiff_apply, fourierConv_apply]
      have hcoe : (slidingStep 1 n : ℝ → ℂ) =ᵐ[volume]
          (Ioo (-(n : ℝ) - 1) (-(n : ℝ))).indicator 1 := coeFn_slidingStep 1 n
      have hae : (fun t : ℝ ↦ (shiftedSmoothCutoff k) (3 - t) * (slidingStep 1 n : ℝ → ℂ) t) =ᵐ[
          volume] fun t : ℝ ↦ (Ioo (-(n : ℝ) - 1) (-(n : ℝ))).indicator (1 : ℝ → ℂ) t := by
        filter_upwards [hcoe] with t ht
        rw [ht]
        by_cases hmem : t ∈ Ioo (-(n : ℝ) - 1) (-(n : ℝ))
        · have hge : (1 : ℝ) ≤ (3 - t) - 1 := by linarith [hmem.2, Nat.cast_nonneg (α := ℝ) n]
          have hf1 : shiftedSmoothCutoff k (3 - t) = 1 := by
            rw [shiftedSmoothCutoff_apply, Real.smoothTransition.one_of_one_le hge,
              Complex.ofReal_one]
          rw [hf1, one_mul]
        · rw [indicator_of_notMem hmem, mul_zero]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo]
      simp
    have hle := ContDiffSpace.norm_iteratedDeriv_le_compactSeminorm
      ⟨{3}, isCompact_singleton⟩
      (convOpContDiff k (slidingStep 1 n) (shiftedSmoothCutoff k)).toContDiffSpace
      (Nat.zero_le k) (mem_singleton (3 : ℝ))
    simp only [iteratedDeriv_zero] at hle
    change ‖convOpContDiff k (slidingStep 1 n) (shiftedSmoothCutoff k) 3‖ ≤ _ at hle
    rw [hval3, norm_one] at hle
    exact hle
  have hle0 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hsem_lim
    (Eventually.of_forall hge1)
  linarith

/-- **Erratum 1h (`\label{Prop:continuity}`)**: $g \mapsto R_g$ is discontinuous from
`LeftSupportedLocallyLp 1` equipped with the `{q_K}`-subspace topology into
$\mathcal{L}(C^k_+(\mathbb{R}))$. -/
theorem not_continuous_convOpContDiff_subspace (k : ℕ) :
    ¬ @Continuous (LeftSupportedLocallyLp 1)
        (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k)
        (TopologicalSpace.induced LeftSupportedLocallyLp.toLocallyLp inferInstance) inferInstance
        (convOpContDiffCLM k) := by
  intro hcont
  obtain ⟨f₀, hnot⟩ := exists_not_continuous_convOpContDiff_apply_subspace k
  apply hnot
  have heval : @Continuous (LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k)
      (LeftSupportedContDiff k) inferInstance
      (TopologicalSpace.induced LeftSupportedContDiff.toContDiffSpace inferInstance)
      (fun T ↦ T f₀) :=
    continuous_induced_rng.mpr
      ((LeftSupportedContDiff.continuous_toContDiffSpace k).comp (continuous_eval_const f₀))
  have hcomp : @Continuous (LeftSupportedLocallyLp 1) (LeftSupportedContDiff k)
      (TopologicalSpace.induced LeftSupportedLocallyLp.toLocallyLp inferInstance)
      (TopologicalSpace.induced LeftSupportedContDiff.toContDiffSpace inferInstance)
      (fun g ↦ convOpContDiffCLM k g f₀) :=
    @Continuous.comp _ _ _
      (TopologicalSpace.induced LeftSupportedLocallyLp.toLocallyLp inferInstance)
      inferInstance
      (TopologicalSpace.induced LeftSupportedContDiff.toContDiffSpace inferInstance)
      _ _ heval hcont
  simpa only [convOpContDiffCLM_apply] using hcomp

/-- **Erratum 1i (`\label{Thm:stepdense}`)**: for $f = \mathbf{1}_{[0, \infty)} \in
L^1_{\mathrm{loc}, +}(\mathbb{R})$, no finite step function $s$ satisfies $\|f - s\|_{L^1(K)} < 1/2$
simultaneously for all compact sets $K \subseteq \mathbb{R}$. -/
theorem not_exists_isFiniteStepFunction_forall_compactSeminorm_lt :
    ∃ f : LeftSupportedLocallyLp 1,
      ¬ ∃ (s : ℝ → ℂ) (hs : Distribution.IsFiniteStepFunction s),
        ∀ K : Compacts ℝ,
          LeftSupportedLocallyLp.compactSeminorm 1 K (f - ofFiniteStepFunction 1 s hs) < 1 / 2 := by
  refine ⟨iciOneLeftSupported 1 0, ?_⟩
  rintro ⟨s, hs, hlt⟩
  obtain ⟨R, hR⟩ := hs.hasCompactSupport.isBounded.subset_closedBall 0
  let M := max R 0
  let K : Compacts ℝ := ⟨Icc (M + 1) (M + 2), isCompact_Icc⟩
  have hK1 : LeftSupportedLocallyLp.compactSeminorm 1 K
      (iciOneLeftSupported 1 0 - ofFiniteStepFunction 1 s hs) = 1 := by
    refine compactSeminorm_Icc_one_of_ae_eq (by linarith : M + 1 < M + 2) (by ring) _ ?_
    filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_sub (iciOneLeftSupported 1 0).toLocallyLp
        (ofFiniteStepFunction 1 s hs).toLocallyLp),
      ae_restrict_of_ae (coeFn_iciOneLeftSupported 1 0),
      ae_restrict_of_ae (coeFn_ofFiniteStepFunction 1 s hs),
      ae_restrict_mem measurableSet_Icc] with x h1 h2 h3 hx
    have hx0 : 0 ≤ x := by have : 0 ≤ M := le_max_right R 0; linarith [hx.1]
    have hnot : x ∉ tsupport s := fun hm ↦ by
      have hxR : |x| ≤ R := by simpa [Real.closedBall_eq_Icc, abs_le] using hR hm
      linarith [(le_abs_self x).trans hxR, le_max_left R 0, hx.1]
    have hs0 : s x = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hsub : (iciOneLeftSupported 1 0).toLocallyLp - (ofFiniteStepFunction 1 s hs).toLocallyLp =
        (iciOneLeftSupported 1 0 - ofFiniteStepFunction 1 s hs).toLocallyLp := rfl
    rw [← hsub]
    change (((iciOneLeftSupported 1 0).toLocallyLp - (ofFiniteStepFunction 1 s hs).toLocallyLp :
      LocallyLp 1) : ℝ → ℂ) x = 1
    rw [h1, Pi.sub_apply, h2, h3, hs0, indicator_of_mem (mem_Ici.mpr hx0), Pi.one_apply, sub_zero]
  linarith [hlt K]

/-! ### Erratum 2: Remark `(iii*)` and `T(h₁)` on $C^k_+(\mathbb{R})$ -/

/-- **Erratum 2a (Remark `(iii*)`)**: no element of $L^p_{\mathrm{loc}, +}(\mathbb{R})$ satisfies
$f > 0$ almost everywhere on $\mathbb{R}$. -/
theorem not_exists_leftSupportedLocallyLp_pos_ae (p : ℝ≥0∞) :
    ¬ ∃ f : LeftSupportedLocallyLp p, ∀ᵐ t ∂volume, (0 : ℂ) < (f : ℝ → ℂ) t := by
  rintro ⟨f, hf⟩
  obtain ⟨a, ha⟩ := f.ae_eq_zero_Iio
  have hfalse : ∀ᵐ t ∂volume.restrict (Iio a), False :=
    ((ae_restrict_of_ae hf).and ha).mono fun t ⟨hpos, h0⟩ ↦ by
      rw [h0, Pi.zero_apply] at hpos; exact lt_irrefl _ hpos
  have hv : volume (Iio a) = 0 := by simpa using ae_iff.mp hfalse
  rw [Real.volume_Iio] at hv
  exact ENNReal.top_ne_zero hv

/-- **Erratum 2b (Remark `(iii*)`)**: no element of $C^k_+(\mathbb{R})$ satisfies $f > 0$ almost
everywhere on $\mathbb{R}$. -/
theorem not_exists_leftSupportedContDiff_pos_ae (k : ℕ) :
    ¬ ∃ f : LeftSupportedContDiff k, ∀ᵐ t ∂volume, (0 : ℂ) < f t := by
  rintro ⟨f, hf⟩
  obtain ⟨a, ha⟩ := f.exists_eq_zero_of_lt
  have hfalse : ∀ᵐ t ∂volume.restrict (Iio a), False :=
    ((ae_restrict_of_ae hf).and (ae_restrict_mem measurableSet_Iio)).mono fun t ⟨hpos, hlt⟩ ↦ by
      rw [ha t hlt] at hpos; exact lt_irrefl _ hpos
  have hv : volume (Iio a) = 0 := by simpa using ae_iff.mp hfalse
  rw [Real.volume_Iio] at hv
  exact ENNReal.top_ne_zero hv

/-- **Erratum 2c (Remark `(iii*)`)**: no element of $C^k_+(\mathbb{R})$ is strictly positive
everywhere on $\mathbb{R}$. -/
theorem not_exists_leftSupportedContDiff_pos (k : ℕ) :
    ¬ ∃ f : LeftSupportedContDiff k, ∀ t : ℝ, (0 : ℂ) < f t := by
  rintro ⟨f, hf⟩
  obtain ⟨a, ha⟩ := f.exists_eq_zero_of_lt
  have hlt := hf (a - 1)
  rw [ha (a - 1) (by linarith)] at hlt
  exact lt_irrefl _ hlt

/-- **Erratum 2d (`\label{lem:root_without_assuming_Rg}`)**: for every $k \in \mathbb{N}$, the
Heaviside kernel $h_1 = \mathbf{1}_{(0, \infty)}$ does not belong to $C^k_+(\mathbb{R})$, so
$T(h_1)$ cannot be formed when $T$ acts on $C^k_+(\mathbb{R})$. -/
theorem not_exists_leftSupportedContDiff_ae_eq_rlKernel_one (k : ℕ) :
    ¬ ∃ g : LeftSupportedContDiff k, (g : ℝ → ℂ) =ᵐ[volume] rlKernel 1 := by
  rintro ⟨g, hg⟩
  have hleft : ∀ x < (0 : ℝ), g x = 0 := fun x hx ↦ by
    by_contra hne
    have hopen : IsOpen {t : ℝ | t < 0 ∧ g t ≠ 0} :=
      isOpen_Iio.inter (isOpen_ne_fun g.contDiff.continuous continuous_const)
    have hv_ne : volume {t : ℝ | t < 0 ∧ g t ≠ 0} ≠ 0 :=
      hopen.measure_ne_zero volume ⟨x, hx, hne⟩
    have hae : ∀ᵐ t ∂volume, ¬ (t < 0 ∧ g t ≠ 0) :=
      hg.mono fun t ht ⟨hlt, hgn⟩ ↦ hgn (ht.trans (rlKernel_of_nonpos hlt.le))
    exact hv_ne (by convert ae_iff.mp hae using 2; simp)
  have hright : ∀ x > (0 : ℝ), g x = 1 := fun x hx ↦ by
    by_contra hne
    have hopen : IsOpen {t : ℝ | 0 < t ∧ g t ≠ 1} :=
      isOpen_Ioi.inter (isOpen_ne_fun g.contDiff.continuous continuous_const)
    have hv_ne : volume {t : ℝ | 0 < t ∧ g t ≠ 1} ≠ 0 :=
      hopen.measure_ne_zero volume ⟨x, hx, hne⟩
    have hae : ∀ᵐ t ∂volume, ¬ (0 < t ∧ g t ≠ 1) :=
      hg.mono fun t ht ⟨hgt, hgn⟩ ↦ hgn (ht.trans (by simp [rlKernel_one, hgt]))
    exact hv_ne (by convert ae_iff.mp hae using 2; simp)
  have hlim0 : Tendsto (fun t : ℝ ↦ g t) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hleft t ht).symm)
  have hlim1 : Tendsto (fun t : ℝ ↦ g t) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hright t ht).symm)
  have hg0 : g 0 = 0 :=
    tendsto_nhds_unique (g.contDiff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      hlim0
  have hg1 : g 0 = 1 :=
    tendsto_nhds_unique (g.contDiff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      hlim1
  exact zero_ne_one (hg0.symm.trans hg1)

/-! ### Erratum 3: Section 6 and Distributional Positivity (`\label{Thm:D'}`) -/

/-- **Erratum 3a (`\label{Thm:D'}`)**: $L^1_{\mathrm{loc}}(\mathbb{R}) \not\subseteq
\mathcal{D}'_+(\mathbb{R})$ — the constant function $1$ is locally integrable yet does not have
left-bounded distributional support. -/
theorem not_exists_dsupport_const_one_subset_Ici :
    LocallyIntegrable (fun _ : ℝ ↦ (1 : ℂ)) volume ∧
      ¬ ∃ a : ℝ,
        Distribution.dsupport (Distribution.ofFun (⊤ : Opens ℝ) (fun _ : ℝ ↦ (1 : ℂ)) volume ⊤) ⊆
          Ici a := by
  refine ⟨locallyIntegrable_const (1 : ℂ), ?_⟩
  rintro ⟨a, ha⟩
  rw [Distribution.dsupport_ofFun_subset_Ici_iff (locallyIntegrable_const (1 : ℂ)) a] at ha
  have hfalse : ∀ᵐ x ∂volume.restrict (Iio a), False :=
    ha.mono fun _ h1 ↦ one_ne_zero h1
  have hv : volume (Iio a) = 0 := by simpa using ae_iff.mp hfalse
  rw [Real.volume_Iio] at hv
  exact ENNReal.top_ne_zero hv

/-- **Erratum 3b (`\label{Thm:D'}`)**: no left-supported function on $\mathbb{R}$ is strictly
positive almost everywhere. -/
theorem not_exists_ae_zero_Iio_and_pos_ae :
    ¬ ∃ f : ℝ → ℂ, (∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0) ∧ ∀ᵐ x ∂volume, (0 : ℂ) < f x := by
  rintro ⟨f, ⟨a, ha⟩, hf⟩
  have hfalse : ∀ᵐ x ∂volume.restrict (Iio a), False :=
    ((ae_restrict_of_ae hf).and ha).mono fun x ⟨hpos, h0⟩ ↦ by
      rw [h0, Pi.zero_apply] at hpos; exact lt_irrefl _ hpos
  have hv : volume (Iio a) = 0 := by simpa using ae_iff.mp hfalse
  rw [Real.volume_Iio] at hv
  exact ENNReal.top_ne_zero hv

/-- Non-standard twisted fractional integral family $J_\alpha = e^{2 \pi i \alpha}
I^\alpha_{-\infty}$ on $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$. -/
def twistedRlDistOp (α : ℝ) (hα : 0 < α) : LeftSupported →L[ℂ] LeftSupported :=
  Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) • rlDistOp α hα

@[simp, grind =]
theorem twistedRlDistOp_apply (α : ℝ) (hα : 0 < α) (f : LeftSupported) :
    twistedRlDistOp α hα f = Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) • rlDistOp α hα f :=
  by rfl

private theorem rlDistOp_rlKernel_one_causalMollifier_pos {α : ℝ} (hα : 0 < α) :
    (0 : ℂ) < rlDistOp α hα (rlDistKernel 1 zero_lt_one) (LeftSupported.causalMollifier 0) := by
  let φ := LeftSupported.causalMollifier 0
  have hnonneg : (0 : ℂ) ≤ rlDistOp α hα (rlDistKernel 1 zero_lt_one) φ :=
    rlDistOp_ofLocallyIntegrable_nonneg hα (locallyIntegrable_rlKernel zero_lt_one)
      ⟨0, rlKernel_ae_eq_zero_Iio 1⟩ (Eventually.of_forall (rlKernel_nonneg zero_lt_one)) φ
      (LeftSupported.causalMollifier_nonneg 0)
  refine lt_of_le_of_ne hnonneg fun heq ↦ ?_
  have hmul : rlDistOp α hα (rlDistKernel 1 zero_lt_one) = rlDistKernel (1 + α) (by linarith) :=
    (rlDistOp_apply α hα _).trans (rlDistKernel_mul_rlDistKernel zero_lt_one hα)
  change 0 = rlDistOp α hα (rlDistKernel 1 zero_lt_one) φ at heq
  rw [hmul, rlDistKernel_apply] at heq
  have hint : Integrable (fun x : ℝ ↦ (φ x : ℂ) * rlKernel (1 + α) x) volume := by
    have hloc1 : LocallyIntegrableOn (rlKernel (1 + α)) ((⊤ : Opens ℝ) : Set ℝ) volume :=
      (locallyIntegrable_rlKernel (by linarith : 0 < 1 + α)).locallyIntegrableOn univ
    simpa [Complex.real_smul] using φ.integrable_smul hloc1
  have hre_int : ∫ x : ℝ, φ x * (rlKernel (1 + α) x).re = 0 := by
    have hre := congrArg Complex.re heq.symm
    rw [Complex.zero_re, ← Complex.reCLM_apply,
      (Complex.reCLM.integral_comp_comm hint).symm] at hre
    simpa using hre
  have hcont_re : Continuous fun x : ℝ ↦ φ x * (rlKernel (1 + α) x).re := by
    refine φ.contDiff.continuous.mul ?_
    have heq_re : (fun x : ℝ ↦ (rlKernel (1 + α) x).re) =
        fun x : ℝ ↦ (max x 0) ^ α / Real.Gamma (1 + α) := by
      ext x; by_cases hx : 0 < x
      · rw [rlKernel_of_pos hx, max_eq_left hx.le, Complex.ofReal_re]; ring_nf
      · rw [rlKernel_of_nonpos (not_lt.mp hx), max_eq_right (not_lt.mp hx),
          Real.zero_rpow hα.ne', zero_div, Complex.zero_re]
    rw [heq_re]
    exact ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hα.le).div_const _
  have hnonneg_re : ∀ x : ℝ, 0 ≤ φ x * (rlKernel (1 + α) x).re := fun x ↦
    mul_nonneg (LeftSupported.causalMollifier_nonneg 0 x)
      (Complex.le_def.mp (rlKernel_nonneg (by linarith : 0 < 1 + α) x)).1
  have hprod_ae := (integral_eq_zero_iff_of_nonneg hnonneg_re
    (by simpa [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hint)).mp hre_int
  have hprod0 : ∀ x : ℝ, φ x * (rlKernel (1 + α) x).re = 0 := fun x ↦ by
    by_contra hne
    exact (isOpen_ne_fun hcont_re continuous_const).measure_ne_zero volume ⟨x, hne⟩
      (ae_iff.mp hprod_ae)
  have hφ_zero : ∀ x : ℝ, φ x = 0 := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact image_eq_zero_of_notMem_tsupport fun hm ↦
        not_le_of_gt hx ((LeftSupported.tsupport_causalMollifier_subset 0 hm).1)
    · have hlim : Tendsto (fun t : ℝ ↦ φ t) (𝓝[>] 0) (𝓝 (φ 0)) :=
        φ.contDiff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hpos_zero : ∀ t ∈ Ioi (0 : ℝ), 0 = φ t := fun t ht ↦ by
        have hker_pos : 0 < (rlKernel (1 + α) t).re :=
          (Complex.lt_def.mp (rlKernel_pos (by linarith : 0 < 1 + α) ht)).1
        exact ((mul_eq_zero.mp (hprod0 t)).resolve_right hker_pos.ne').symm
      exact tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin hpos_zero))
    · have hker_pos : 0 < (rlKernel (1 + α) x).re :=
        (Complex.lt_def.mp (rlKernel_pos (by linarith : 0 < 1 + α) hx)).1
      exact (mul_eq_zero.mp (hprod0 x)).resolve_right hker_pos.ne'
  have hint1 := LeftSupported.causalMollifier_integral 0
  simp [φ, hφ_zero] at hint1

/-- **Erratum 3c (`\label{Thm:D'}`)**: without requiring test-function nonnegativity $\varphi \ge 0$
in axiom `(iii)`, the family $J_\alpha = e^{2 \pi i \alpha} I^\alpha_{-\infty}$ satisfies `(i)`,
`(ii)`, `(iv)`, `(v)`, satisfies weak positivity at $\alpha = 1/2$ with a real test function
$\varphi = -\psi$ where $\langle I^{1/2}_{-\infty} f, \varphi \rangle < 0$ (refuting the deduction
in the proof), satisfies complex-test-function weak positivity for all $\alpha > 0$, yet differs
from $I^\alpha_{-\infty}$ at $\alpha = 1/2$. -/
theorem twistedRlDistOp_counterexample :
    let J : ℝ → LeftSupported →L[ℂ] LeftSupported :=
      fun α ↦ if hα : 0 < α then twistedRlDistOp α hα else 0
    J 1 = rlDistOp 1 zero_lt_one ∧
      (∀ {α β : ℝ}, 0 < α → 0 < β → J α ∘L J β = J (α + β)) ∧
      ContinuousOn J (Ioi 0) ∧
      (∀ {α τ : ℝ}, 0 < α →
        J α ∘L LeftSupported.shiftCLM τ = LeftSupported.shiftCLM τ ∘L J α) ∧
      (∃ (f : ℝ → ℂ) (hf_loc : LocallyIntegrable f volume)
        (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0) (φ : 𝓓((⊤ : Opens ℝ), ℝ)),
        (∀ᵐ x ∂volume, (0 : ℂ) ≤ f x) ∧ (∀ x ∈ Ioi (0 : ℝ), (0 : ℂ) < f x) ∧
        (0 : ℂ) < J (1 / 2) (LeftSupported.ofLocallyIntegrable f hf_loc ha) φ ∧
        rlDistOp (1 / 2) (by norm_num) (LeftSupported.ofLocallyIntegrable f hf_loc ha) φ < 0) ∧
      (∀ {α : ℝ} (hα : 0 < α),
        ∃ (f : ℝ → ℂ) (hf_loc : LocallyIntegrable f volume)
          (ha : ∃ a : ℝ, f =ᵐ[volume.restrict (Iio a)] 0)
          (φ₁ φ₂ : 𝓓((⊤ : Opens ℝ), ℝ)),
          (∀ᵐ x ∂volume, (0 : ℂ) ≤ f x) ∧ (∀ x ∈ Ioi (0 : ℝ), (0 : ℂ) < f x) ∧
          (0 : ℂ) <
            J α (LeftSupported.ofLocallyIntegrable f hf_loc ha) φ₁ +
              Complex.I * J α (LeftSupported.ofLocallyIntegrable f hf_loc ha) φ₂) ∧
      J (1 / 2) ≠ rlDistOp (1 / 2) (by norm_num) := by
  dsimp only
  have h1 : (if h : (0 : ℝ) < 1 then twistedRlDistOp 1 h else 0) = rlDistOp 1 zero_lt_one := by
    rw [dite_eq_left zero_lt_one, twistedRlDistOp]
    simp [Complex.exp_two_pi_mul_I]
  have hsemi : ∀ {α β : ℝ}, 0 < α → 0 < β →
      (if h : 0 < α then twistedRlDistOp α h else 0) ∘L
        (if h : 0 < β then twistedRlDistOp β h else 0) =
      if h : 0 < α + β then twistedRlDistOp (α + β) h else 0 := by
    intro α β hα hβ
    rw [dite_eq_left hα, dite_eq_left hβ, dite_eq_left (add_pos hα hβ)]
    simp only [twistedRlDistOp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      smul_smul, rlDistOp_comp hα hβ]
    congr 1
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hcont : ContinuousOn (fun α : ℝ ↦ if h : 0 < α then twistedRlDistOp α h else 0) (Ioi 0) := by
    have heq : (fun α : ℝ ↦ if h : 0 < α then twistedRlDistOp α h else 0) =
        fun α : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) •
          (if h : 0 < α then rlDistOp α h else 0) := by
      ext α; split_ifs <;> simp [twistedRlDistOp]
    rw [heq]
    have hscalar : Continuous fun α : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact hscalar.continuousOn.smul continuousOn_rlDistOp
  have hshift : ∀ {α τ : ℝ}, 0 < α →
      (if h : 0 < α then twistedRlDistOp α h else 0) ∘L LeftSupported.shiftCLM τ =
        LeftSupported.shiftCLM τ ∘L (if h : 0 < α then twistedRlDistOp α h else 0) := by
    intro α τ hα
    rw [dite_eq_left hα]
    simp only [twistedRlDistOp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      rlDistOp_shift_comm hα τ]
  have hhalf_eq : (if h : (0 : ℝ) < 1 / 2 then twistedRlDistOp (1 / 2) h else 0) =
      -rlDistOp (1 / 2) (by norm_num) := by
    rw [dite_eq_left (by norm_num : (0 : ℝ) < 1 / 2), twistedRlDistOp]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      rw [show (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
        push_cast; ring]
      exact Complex.exp_pi_mul_I
    rw [hexp, neg_one_smul]
  refine ⟨h1, hsemi, hcont, hshift, ?_, ?_, ?_⟩
  · refine ⟨rlKernel 1, locallyIntegrable_rlKernel zero_lt_one, ⟨0, rlKernel_ae_eq_zero_Iio 1⟩,
      -LeftSupported.causalMollifier 0, Eventually.of_forall (rlKernel_nonneg zero_lt_one),
      fun x hx ↦ rlKernel_pos zero_lt_one hx, ?_, ?_⟩
    · have hpos := rlDistOp_rlKernel_one_causalMollifier_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [hhalf_eq]
      change (0 : ℂ) <
        (-rlDistOp (1 / 2) (by norm_num) (rlDistKernel 1 zero_lt_one))
          (-LeftSupported.causalMollifier 0)
      rw [LeftSupported.neg_apply, ← LeftSupported.toDistribution_apply, map_neg,
        LeftSupported.toDistribution_apply, neg_neg]
      exact hpos
    · have hpos := rlDistOp_rlKernel_one_causalMollifier_pos (by norm_num : (0 : ℝ) < 1 / 2)
      change rlDistOp (1 / 2) (by norm_num) (rlDistKernel 1 zero_lt_one)
        (-LeftSupported.causalMollifier 0) < 0
      rw [← LeftSupported.toDistribution_apply, map_neg, LeftSupported.toDistribution_apply]
      exact neg_lt_zero.mpr hpos
  · intro α hα
    let φ₁ : 𝓓((⊤ : Opens ℝ), ℝ) := Real.cos (2 * Real.pi * α) • LeftSupported.causalMollifier 0
    let φ₂ : 𝓓((⊤ : Opens ℝ), ℝ) := (-Real.sin (2 * Real.pi * α)) • LeftSupported.causalMollifier 0
    refine ⟨rlKernel 1, locallyIntegrable_rlKernel zero_lt_one, ⟨0, rlKernel_ae_eq_zero_Iio 1⟩,
      φ₁, φ₂, Eventually.of_forall (rlKernel_nonneg zero_lt_one),
      fun x hx ↦ rlKernel_pos zero_lt_one hx, ?_⟩
    rw [dite_eq_left hα, twistedRlDistOp_apply]
    have hmap_smul : ∀ (r : ℝ) (T : LeftSupported) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)),
        T (r • ψ) = (r : ℂ) * T ψ := fun r T ψ ↦ by
      rw [← LeftSupported.toDistribution_apply, ← LeftSupported.toDistribution_apply, map_smul,
        Complex.real_smul]
    have hval1 : (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) •
        rlDistOp α hα (rlDistKernel 1 zero_lt_one)) φ₁ =
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) *
          ((Real.cos (2 * Real.pi * α) : ℂ) *
            rlDistOp α hα (rlDistKernel 1 zero_lt_one) (LeftSupported.causalMollifier 0)) := by
      rw [LeftSupported.smul_apply, hmap_smul]
    have hval2 : (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) •
        rlDistOp α hα (rlDistKernel 1 zero_lt_one)) φ₂ =
        Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) *
          (-(Real.sin (2 * Real.pi * α) : ℂ) *
            rlDistOp α hα (rlDistKernel 1 zero_lt_one) (LeftSupported.causalMollifier 0)) := by
      rw [LeftSupported.smul_apply, hmap_smul]
      push_cast; rfl
    change (0 : ℂ) < (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) •
        rlDistOp α hα (rlDistKernel 1 zero_lt_one)) φ₁ +
      Complex.I * (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) •
        rlDistOp α hα (rlDistKernel 1 zero_lt_one)) φ₂
    rw [hval1, hval2]
    have hinv : Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) *
        ((Real.cos (2 * Real.pi * α) : ℂ) + Complex.I * -(Real.sin (2 * Real.pi * α) : ℂ)) =
        1 := by
      have hneg : ((Real.cos (2 * Real.pi * α) : ℂ) +
          Complex.I * -(Real.sin (2 * Real.pi * α) : ℂ)) =
          Complex.exp (-(2 * Real.pi * Complex.I * (α : ℂ))) := by
        rw [show -(2 * Real.pi * Complex.I * (α : ℂ)) =
            ((-(2 * Real.pi * α) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hneg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hfac : Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) *
          ((Real.cos (2 * Real.pi * α) : ℂ) *
            rlDistOp α hα (rlDistKernel 1 zero_lt_one) (LeftSupported.causalMollifier 0)) +
        Complex.I * (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) *
          (-(Real.sin (2 * Real.pi * α) : ℂ) *
            rlDistOp α hα (rlDistKernel 1 zero_lt_one) (LeftSupported.causalMollifier 0))) =
        (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) *
          ((Real.cos (2 * Real.pi * α) : ℂ) + Complex.I * -(Real.sin (2 * Real.pi * α) : ℂ))) *
          rlDistOp α hα (rlDistKernel 1 zero_lt_one) (LeftSupported.causalMollifier 0) := by
      ring
    rw [hfac, hinv, one_mul]
    exact rlDistOp_rlKernel_one_causalMollifier_pos hα
  · intro heq
    rw [hhalf_eq] at heq
    have hval := congrArg (fun T : LeftSupported →L[ℂ] LeftSupported ↦
      T (rlDistKernel 1 zero_lt_one) (LeftSupported.causalMollifier 0)) heq
    simp only [neg_apply, LeftSupported.neg_apply] at hval
    have hpos := rlDistOp_rlKernel_one_causalMollifier_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have hz : rlDistOp (1 / 2) (by norm_num) (rlDistKernel 1 zero_lt_one)
        (LeftSupported.causalMollifier 0) = 0 := by
      have hz2 : (2 : ℂ) * rlDistOp (1 / 2) (by norm_num) (rlDistKernel 1 zero_lt_one)
          (LeftSupported.causalMollifier 0) = 0 := by
        rw [two_mul]; nth_rw 1 [← hval]; ring
      exact (mul_eq_zero.mp hz2).resolve_left two_ne_zero
    rw [hz] at hpos
    exact lt_irrefl _ hpos

end Papers.arxiv_2608_00021

end
