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

public import PaperLib.Analysis.Distribution.CausalConvolution.StepDensity
public import Papers.arxiv_2608_00021.LeftSupportedSpaces

import PaperLib.Analysis.Convolution.Titchmarsh.Complex

/-!
# Translation and Causal Convolution Operators on Left-Supported Spaces

This module formalizes the continuous translation operators $S_\tau$, Schwartz's integral domain
theorem, and causal Fourier-type convolution $f * g$ on $L^p_{\mathrm{loc}, +}(\mathbb{R})$ and
$C^k_+(\mathbb{R})$ in Section 5 of *Unique axiomatisation of fractional integral operators on the
real line* by Ceren Özden and Arran Fernandez (`arXiv:2608.00021v1`) inside
`Papers.«arxiv-2608.00021»` under standard Lean axioms:

1. **Continuous shift operators**: `shiftLocallyLp` and `shiftContDiff` on the strict inductive
   limit spaces from `LeftSupportedSpaces`.
2. **Schwartz's integral domain theorem (`\label{Prop:intdom:Schwartz}`)**: re-exported on
   `Distribution.LeftSupported` ($\mathcal{D}'_+(\mathbb{R})$).
3. **Separate continuity & injectivity (`\label{Prop:continuity}`,
   `\label{Prop:E_integral_domain}`)**: local seminorm bound `compactSeminorm_convLocallyLp_le`,
   continuous operators `convOpLocallyLp`, and injectivity `convLocallyLp_eq_zero_iff` /
   `convOpLocallyLp_injective`.

## Source correspondence

- `arXiv:2608.00021v1`, Section 5 (`\label{Sec:Lploc}`):
  - `\label{Prop:intdom:Schwartz}`: `schwartz_leftSupported_nonempty_commRing`,
    `schwartz_leftSupported_isDomain`
  - `\label{Prop:continuity}`: `compactSeminorm_convLocallyLp_le`, `convOpLocallyLp`
  - `\label{Prop:E_integral_domain}`: `convLocallyLp_eq_zero_iff`, `convOpLocallyLp_injective`

## Formalization notes

- See `README.md#formalization-notes` (Erratum 1 on `\label{Prop:continuity}`: separate
  continuity fails in the `{q_K}`-subspace topology claimed in Section 5 and holds in the strict
  inductive limit LF topology formalized here; explicit counterexamples are in
  `ErrataCounterexamples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00021

open Bornology ContinuousLinearMap Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexOrder ContDiff Convolution ENNReal NNReal Pointwise Topology Uniformity

/-! ### Continuous Translation Operators $S_\tau$ -/

private lemma memLp_shift_sub_right {p : ℝ≥0∞} (τ : ℝ) {g : ℝ → ℂ} {S : Set ℝ}
    (hS : MeasurableSet S)
    (hg : MemLp g p (volume.restrict ((fun x : ℝ ↦ x - τ) '' S))) :
    MemLp (fun x : ℝ ↦ g (x - τ)) p (volume.restrict S) := by
  have hS' : MeasurableSet ((fun x : ℝ ↦ x - τ) '' S) :=
    (MeasurableEquiv.subRight τ).measurableEmbedding.measurableSet_image.mpr hS
  have hind : S.indicator (fun x : ℝ ↦ g (x - τ)) =
      (((fun x : ℝ ↦ x - τ) '' S).indicator g) ∘ (fun x : ℝ ↦ x - τ) := by
    ext x; by_cases hx : x ∈ S
    · simp [hx, mem_image_of_mem _ hx]
    · have hx' : x - τ ∉ (fun x : ℝ ↦ x - τ) '' S :=
        fun ⟨y, hy, hyx⟩ ↦ hx ((by dsimp at hyx; linarith : y = x) ▸ hy)
      simp [hx, hx']
  rw [← memLp_indicator_iff_restrict hS.nullMeasurableSet, hind]
  exact ((memLp_indicator_iff_restrict hS'.nullMeasurableSet).mpr hg).comp_measurePreserving
    (measurePreserving_sub_right volume τ)

private lemma eLpNorm_shift_sub_right (p : ℝ≥0∞) (τ : ℝ) {g : ℝ → ℂ} {S : Set ℝ}
    (hS : MeasurableSet S)
    (hg : AEStronglyMeasurable g (volume.restrict ((fun x : ℝ ↦ x - τ) '' S))) :
    eLpNorm (fun x : ℝ ↦ g (x - τ)) p (volume.restrict S) =
      eLpNorm g p (volume.restrict ((fun x : ℝ ↦ x - τ) '' S)) := by
  have hS' : MeasurableSet ((fun x : ℝ ↦ x - τ) '' S) :=
    (MeasurableEquiv.subRight τ).measurableEmbedding.measurableSet_image.mpr hS
  have hind : S.indicator (fun x : ℝ ↦ g (x - τ)) =
      (((fun x : ℝ ↦ x - τ) '' S).indicator g) ∘ (fun x : ℝ ↦ x - τ) := by
    ext x; by_cases hx : x ∈ S
    · simp [hx, mem_image_of_mem _ hx]
    · have hx' : x - τ ∉ (fun x : ℝ ↦ x - τ) '' S :=
        fun ⟨y, hy, hyx⟩ ↦ hx ((by dsimp at hyx; linarith : y = x) ▸ hy)
      simp [hx, hx']
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet, hind,
    eLpNorm_comp_measurePreserving
      ((aestronglyMeasurable_indicator_iff hS').mpr hg) (measurePreserving_sub_right volume τ),
    eLpNorm_indicator_eq_eLpNorm_restrict hS'.nullMeasurableSet]

private lemma ae_zero_shift_sub_right {a : ℝ} (τ : ℝ) {g : ℝ → ℂ}
    (hg : g =ᵐ[volume.restrict (Iio a)] 0) :
    (fun x : ℝ ↦ g (x - τ)) =ᵐ[volume.restrict (Iio (a + τ))] 0 := by
  change ∀ᵐ x ∂volume.restrict (Iio (a + τ)), g (x - τ) = 0
  change ∀ᵐ x ∂volume.restrict (Iio a), g x = 0 at hg
  rw [ae_restrict_iff' measurableSet_Iio] at hg ⊢
  have hmp := (measurePreserving_sub_right volume τ).quasiMeasurePreserving.tendsto_ae.eventually hg
  filter_upwards [hmp] with x hx hxa
  exact hx (by simp only [mem_Iio] at hxa ⊢; linarith)

private theorem shiftLocallyLpMemLp {p : ℝ≥0∞} (τ : ℝ) (u : LocallyLp p) (K : Compacts ℝ) :
    MemLp (fun x : ℝ ↦ u (x - τ)) p (volume.restrict (K : Set ℝ)) :=
  memLp_shift_sub_right τ K.isCompact.measurableSet
    (u.2 (K.map (fun x ↦ x - τ) (continuous_sub_right τ)))

private def shiftLocallyLpToLocLM (p : ℝ≥0∞) (τ : ℝ) : LocallyLp p →ₗ[ℂ] LocallyLp p where
  toFun u := LocallyLp.ofMemLp (fun x : ℝ ↦ u (x - τ)) (shiftLocallyLpMemLp τ u)
  map_add' u v := LocallyLp.ext (by
    have hadd := (measurePreserving_sub_right volume τ).quasiMeasurePreserving.ae_eq_comp
      (LocallyLp.coeFn_add u v)
    filter_upwards [LocallyLp.coeFn_ofMemLp _ (shiftLocallyLpMemLp τ (u + v)),
      LocallyLp.coeFn_add (LocallyLp.ofMemLp _ (shiftLocallyLpMemLp τ u))
        (LocallyLp.ofMemLp _ (shiftLocallyLpMemLp τ v)),
      LocallyLp.coeFn_ofMemLp _ (shiftLocallyLpMemLp τ u),
      LocallyLp.coeFn_ofMemLp _ (shiftLocallyLpMemLp τ v), hadd] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]; exact h5)
  map_smul' c u := LocallyLp.ext (by
    simp only [RingHom.id_apply]
    have hsm := (measurePreserving_sub_right volume τ).quasiMeasurePreserving.ae_eq_comp
      (LocallyLp.coeFn_smul c u)
    filter_upwards [LocallyLp.coeFn_ofMemLp _ (shiftLocallyLpMemLp τ (c • u)),
      LocallyLp.coeFn_smul c (LocallyLp.ofMemLp _ (shiftLocallyLpMemLp τ u)),
      LocallyLp.coeFn_ofMemLp _ (shiftLocallyLpMemLp τ u), hsm] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]; exact h4)

private def shiftLocallyLpLM (p : ℝ≥0∞) (τ : ℝ) :
    LeftSupportedLocallyLp p →ₗ[ℂ] LeftSupportedLocallyLp p where
  toFun f := ⟨shiftLocallyLpToLocLM p τ f.toLocallyLp, by
    obtain ⟨a, ha⟩ := f.ae_eq_zero_Iio
    refine ⟨a + τ, ?_⟩
    filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_ofMemLp _
        (shiftLocallyLpMemLp τ f.toLocallyLp)), ae_zero_shift_sub_right τ ha] with x h1 h2
    exact h1.trans h2⟩
  map_add' f g := LeftSupportedLocallyLp.ext (by
    change ((shiftLocallyLpToLocLM p τ (f + g).toLocallyLp : LocallyLp p) : ℝ → ℂ) =ᵐ[volume]
      (shiftLocallyLpToLocLM p τ f.toLocallyLp + shiftLocallyLpToLocLM p τ g.toLocallyLp :
        LocallyLp p)
    rw [LeftSupportedLocallyLp.toLocallyLp_add, map_add])
  map_smul' c f := LeftSupportedLocallyLp.ext (by
    simp only [RingHom.id_apply]
    change ((shiftLocallyLpToLocLM p τ (c • f).toLocallyLp : LocallyLp p) : ℝ → ℂ) =ᵐ[volume]
      (c • shiftLocallyLpToLocLM p τ f.toLocallyLp : LocallyLp p)
    rw [LeftSupportedLocallyLp.toLocallyLp_smul, map_smul])

/-- Continuous right-translation operator $(S_\tau f)(x) = f(x - \tau)$ on
`LeftSupportedLocallyLp p`. -/
def shiftLocallyLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (τ : ℝ) :
    LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p where
  toLinearMap := shiftLocallyLpLM p τ
  cont := LeftSupportedLocallyLp.continuous_linearMap_of_stagewise p (shiftLocallyLpLM p τ)
    fun a ↦ by
      let subIn := {f : LeftSupportedLocallyLp p // (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0}
      let tIn : TopologicalSpace subIn :=
        TopologicalSpace.induced (fun f : subIn ↦ f.1.toLocallyLp) inferInstance
      rw [continuous_iff_continuousAt]; intro f₀
      change Tendsto (fun f : subIn ↦ shiftLocallyLpLM p τ f.1) (@nhds subIn tIn f₀)
        (𝓝 (shiftLocallyLpLM p τ f₀.1))
      let shiftK : Compacts ℝ → Compacts ℝ :=
        fun K ↦ K.map (fun x ↦ x - τ) (continuous_sub_right τ)
      have ha_mem : ∀ f : subIn,
          ((shiftLocallyLpLM p τ f.1 : LeftSupportedLocallyLp p) : ℝ → ℂ) =ᵐ[
            volume.restrict (Iio (a + τ))] 0 := fun f ↦ by
        filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_ofMemLp _
            (shiftLocallyLpMemLp τ f.1.toLocallyLp)),
          ae_zero_shift_sub_right τ f.2] with x h1 h2
        exact h1.trans h2
      refine LeftSupportedLocallyLp.tendsto_of_threshold p (a + τ) ha_mem (ha_mem f₀) ?_
      have htoLoc : Continuous (shiftLocallyLpToLocLM p τ) := by
        rw [(LocallyLp.withSeminorms_compactSeminorm p).continuous_iff_continuous_comp
          (shiftLocallyLpToLocLM p τ)]
        intro K
        have heq : ((LocallyLp.compactSeminorm p K).comp (shiftLocallyLpToLocLM p τ) :
            LocallyLp p → ℝ) = LocallyLp.compactSeminorm p (shiftK K) := by
          ext u
          rw [Seminorm.comp_apply, LocallyLp.compactSeminorm_apply,
            LocallyLp.compactSeminorm_apply]
          change (eLpNorm (LocallyLp.ofMemLp (fun x : ℝ ↦ u (x - τ)) (shiftLocallyLpMemLp τ u) :
            ℝ → ℂ) p (volume.restrict (K : Set ℝ))).toReal =
            (eLpNorm (u : ℝ → ℂ) p (volume.restrict (shiftK K : Set ℝ))).toReal
          rw [eLpNorm_congr_ae (ae_restrict_of_ae (LocallyLp.coeFn_ofMemLp _
              (shiftLocallyLpMemLp τ u))),
            eLpNorm_shift_sub_right p τ K.isCompact.measurableSet
              (u.2 (shiftK K)).aestronglyMeasurable]; rfl
        rw [heq]; exact (LocallyLp.withSeminorms_compactSeminorm p).continuous_seminorm (shiftK K)
      have hdom : Continuous[tIn, inferInstance] (fun f : subIn ↦ f.1.toLocallyLp) :=
        continuous_induced_dom
      exact (htoLoc.comp hdom).tendsto f₀

theorem coeFn_shiftLocallyLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (τ : ℝ) (f : LeftSupportedLocallyLp p) :
    (shiftLocallyLp p τ f : ℝ → ℂ) =ᵐ[volume] fun x ↦ f (x - τ) :=
  LocallyLp.coeFn_ofMemLp _ (shiftLocallyLpMemLp τ f.toLocallyLp)

theorem compactSeminorm_shiftLocallyLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (τ : ℝ) (K : Compacts ℝ)
    (f : LeftSupportedLocallyLp p) :
    LeftSupportedLocallyLp.compactSeminorm p K (shiftLocallyLp p τ f) =
      LeftSupportedLocallyLp.compactSeminorm p (K.map (fun x ↦ x - τ) (continuous_sub_right τ))
        f := by
  rw [LeftSupportedLocallyLp.compactSeminorm_apply, LeftSupportedLocallyLp.compactSeminorm_apply,
    eLpNorm_congr_ae (ae_restrict_of_ae (coeFn_shiftLocallyLp p τ f)),
    eLpNorm_shift_sub_right p τ K.isCompact.measurableSet
      (f.toLocallyLp.2 (K.map (fun x ↦ x - τ) (continuous_sub_right τ))).aestronglyMeasurable]
  rfl

@[simp]
theorem shiftLocallyLp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    shiftLocallyLp p 0 = ContinuousLinearMap.id ℂ (LeftSupportedLocallyLp p) := by
  ext f; filter_upwards [coeFn_shiftLocallyLp p 0 f] with x hx; simpa using hx

theorem shiftLocallyLp_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (τ₁ τ₂ : ℝ) :
    shiftLocallyLp p (τ₁ + τ₂) = (shiftLocallyLp p τ₁).comp (shiftLocallyLp p τ₂) := by
  ext f; rw [ContinuousLinearMap.comp_apply]
  have h1 := coeFn_shiftLocallyLp p (τ₁ + τ₂) f
  have h2 := coeFn_shiftLocallyLp p τ₁ (shiftLocallyLp p τ₂ f)
  have h3 := (measurePreserving_sub_right volume τ₁).quasiMeasurePreserving.ae_eq_comp
    (coeFn_shiftLocallyLp p τ₂ f)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  have hx3' : (shiftLocallyLp p τ₂ f : ℝ → ℂ) (x - τ₁) = f (x - τ₁ - τ₂) := hx3
  rw [hx1, hx2, hx3', sub_sub]

private def shiftContDiffToCdLM (k : ℕ) (τ : ℝ) : ContDiffSpace k →ₗ[ℂ] ContDiffSpace k where
  toFun u := ⟨fun x ↦ u (x - τ), u.contDiff.comp (contDiff_id.sub contDiff_const)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def shiftContDiffLM (k : ℕ) (τ : ℝ) :
    LeftSupportedContDiff k →ₗ[ℂ] LeftSupportedContDiff k where
  toFun f := ⟨shiftContDiffToCdLM k τ f.toContDiffSpace, by
    obtain ⟨a, ha⟩ := f.eq_zero_of_lt
    exact ⟨a + τ, fun x hx ↦ ha (x - τ) (by linarith)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Continuous right-translation operator $(S_\tau f)(x) = f(x - \tau)$ on
`LeftSupportedContDiff k`. -/
def shiftContDiff (k : ℕ) (τ : ℝ) : LeftSupportedContDiff k →L[ℂ] LeftSupportedContDiff k where
  toLinearMap := shiftContDiffLM k τ
  cont := LeftSupportedContDiff.continuous_linearMap_of_stagewise k (shiftContDiffLM k τ)
    fun a ↦ by
      let subIn := {f : LeftSupportedContDiff k // ∀ x < a, f x = 0}
      let tIn : TopologicalSpace subIn :=
        TopologicalSpace.induced (fun f : subIn ↦ f.1.toContDiffSpace) inferInstance
      rw [continuous_iff_continuousAt]; intro f₀
      change Tendsto (fun f : subIn ↦ shiftContDiffLM k τ f.1) (@nhds subIn tIn f₀)
        (𝓝 (shiftContDiffLM k τ f₀.1))
      let shiftK : Compacts ℝ → Compacts ℝ :=
        fun K ↦ K.map (fun x ↦ x - τ) (continuous_sub_right τ)
      refine LeftSupportedContDiff.tendsto_of_threshold k (a + τ)
        (fun f x hx ↦ f.2 (x - τ) (by linarith)) (fun x hx ↦ f₀.2 (x - τ) (by linarith)) ?_
      have htoCd : Continuous (shiftContDiffToCdLM k τ) := by
        rw [(ContDiffSpace.withSeminorms_compactSeminorm k).continuous_iff_continuous_comp
          (shiftContDiffToCdLM k τ)]
        intro K
        have hiter : ∀ (u : ContDiffSpace k) (j : ℕ) (x : ℝ),
            iteratedDeriv j (fun z : ℝ ↦ u (z - τ)) x = iteratedDeriv j u (x - τ) := fun u j x ↦ by
          have hcomp : (fun z : ℝ ↦ u (z - τ)) = fun z ↦ (u : ℝ → ℂ) (z + -τ) :=
            funext fun z ↦ by simp [sub_eq_add_neg]
          rw [hcomp, iteratedDeriv_comp_add_const, sub_eq_add_neg]
        have heq : ((ContDiffSpace.compactSeminorm k K).comp (shiftContDiffToCdLM k τ) :
            ContDiffSpace k → ℝ) = ContDiffSpace.compactSeminorm k (shiftK K) := by
          ext u
          rw [Seminorm.comp_apply, ContDiffSpace.compactSeminorm_apply,
            ContDiffSpace.compactSeminorm_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1; ext y; simp only [mem_image, Compacts.coe_map, shiftK]
          exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x - τ, mem_image_of_mem _ hx,
              (congrArg norm (hiter u j x)).symm.trans hy⟩,
            fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, (congrArg norm (hiter u j x)).trans hy⟩⟩
        rw [heq]
        exact (ContDiffSpace.withSeminorms_compactSeminorm k).continuous_seminorm (shiftK K)
      have hdom : Continuous[tIn, inferInstance] (fun f : subIn ↦ f.1.toContDiffSpace) :=
        continuous_induced_dom
      exact (htoCd.comp hdom).tendsto f₀

@[simp, grind =]
theorem shiftContDiff_apply (k : ℕ) (τ : ℝ) (f : LeftSupportedContDiff k) (x : ℝ) :
    shiftContDiff k τ f x = f (x - τ) := by rfl

@[simp]
theorem shiftContDiff_zero (k : ℕ) :
    shiftContDiff k 0 = ContinuousLinearMap.id ℂ (LeftSupportedContDiff k) := by
  ext f x; simp

theorem shiftContDiff_add (k : ℕ) (τ₁ τ₂ : ℝ) :
    shiftContDiff k (τ₁ + τ₂) = (shiftContDiff k τ₁).comp (shiftContDiff k τ₂) := by
  ext f x; simp [sub_sub]

/-! ### Schwartz's Integral Domain Theorem on $\mathcal{D}'_+(\mathbb{R})$
(`\label{Prop:intdom:Schwartz}`) -/

/-- **Schwartz's integral domain theorem (`\label{Prop:intdom:Schwartz}`)**: the space
$\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$ (`Distribution.LeftSupported`) of left-supported
distributions forms a commutative ring under convolution. -/
theorem schwartz_leftSupported_nonempty_commRing : Nonempty (CommRing Distribution.LeftSupported) :=
  ⟨inferInstance⟩

/-- **Schwartz's integral domain theorem (`\label{Prop:intdom:Schwartz}`)**:
$\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$ (`Distribution.LeftSupported`) is an integral domain
(`IsDomain`): it has no nonzero zero divisors under convolution. -/
theorem schwartz_leftSupported_isDomain : IsDomain Distribution.LeftSupported := inferInstance

theorem schwartz_leftSupported_eq_zero_or_eq_zero_of_mul_eq_zero
    {T S : Distribution.LeftSupported} (h : T * S = 0) : T = 0 ∨ S = 0 :=
  mul_eq_zero.mp h

private lemma image_sub_right_Icc (c a b : ℝ) :
    (fun x : ℝ ↦ x - c) '' Icc a b = Icc (a - c) (b - c) := by
  ext y; simp only [mem_image, mem_Icc]
  exact ⟨fun ⟨x, ⟨h1, h2⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨y + c, ⟨by linarith, by linarith⟩, by ring⟩⟩

private lemma memLp_fourierConv_Icc_and_eLpNorm_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : LeftSupportedLocallyLp p} {g : LeftSupportedLocallyLp 1} {a b M : ℝ}
    (ha : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0)
    (hb : (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0) :
    MemLp (fourierConv f g) p (volume.restrict (Icc (a + b) M)) ∧
      eLpNorm (fourierConv f g) p (volume.restrict (Icc (a + b) M)) ≤
        eLpNorm (f : ℝ → ℂ) p (volume.restrict (Icc a (M - b))) *
          eLpNorm (g : ℝ → ℂ) 1 (volume.restrict (Icc b (M - a))) := by
  let T := M - (a + b)
  let fa : ℝ → ℂ := fun t ↦ f (t - (-a))
  let gb : ℝ → ℂ := fun t ↦ g (t - (-b))
  have himg_a : (fun t : ℝ ↦ t - (-a)) '' Icc 0 T = Icc a (M - b) := by
    rw [image_sub_right_Icc (-a) 0 T]; congr 1
    · ring
    · rw [show T = M - (a + b) from rfl]; ring
  have himg_b : (fun t : ℝ ↦ t - (-b)) '' Icc 0 T = Icc b (M - a) := by
    rw [image_sub_right_Icc (-b) 0 T]; congr 1
    · ring
    · rw [show T = M - (a + b) from rfl]; ring
  have himg_ab : (fun x : ℝ ↦ x - (a + b)) '' Icc (a + b) M = Icc 0 T := by
    rw [image_sub_right_Icc (a + b) (a + b) M]; congr 1; ring
  have hfa_mem : MemLp fa p (volume.restrict (Icc 0 T)) :=
    memLp_shift_sub_right (-a) isCompact_Icc.measurableSet
      (himg_a ▸ f.toLocallyLp.2 ⟨Icc a (M - b), isCompact_Icc⟩)
  have hgb_mem : MemLp gb 1 (volume.restrict (Icc 0 T)) :=
    memLp_shift_sub_right (-b) isCompact_Icc.measurableSet
      (himg_b ▸ g.toLocallyLp.2 ⟨Icc b (M - a), isCompact_Icc⟩)
  have hpos_mem := memLp_posConvolution_mul_complex_Icc (Fact.out : 1 ≤ p) hfa_mem
    (memLp_one_iff_integrable.mp hgb_mem)
  have heq_pos : fourierConv f g =
      fun x ↦ posConvolution fa gb (ContinuousLinearMap.mul ℝ ℂ) volume (x - (a + b)) := by
    ext x; rw [fourierConv_def]
    simpa [fa, gb, sub_neg_eq_add] using
      leftSupported_convolution_mul_complex_eq_posConvolution ha hb x
  refine ⟨heq_pos ▸ memLp_shift_sub_right (a + b) isCompact_Icc.measurableSet (himg_ab ▸ hpos_mem),
    ?_⟩
  rw [heq_pos, eLpNorm_shift_sub_right p (a + b) isCompact_Icc.measurableSet
    (himg_ab ▸ hpos_mem.aestronglyMeasurable), himg_ab]
  refine (eLpNorm_posConvolution_mul_complex_Icc_le (Fact.out : 1 ≤ p)
    hfa_mem.aestronglyMeasurable hgb_mem.aestronglyMeasurable).trans_eq ?_
  rw [eLpNorm_shift_sub_right p (-a) isCompact_Icc.measurableSet
      (himg_a ▸ (f.toLocallyLp.2 ⟨Icc a (M - b), isCompact_Icc⟩).aestronglyMeasurable),
    eLpNorm_shift_sub_right 1 (-b) isCompact_Icc.measurableSet
      (himg_b ▸ (g.toLocallyLp.2 ⟨Icc b (M - a), isCompact_Icc⟩).aestronglyMeasurable),
    himg_a, himg_b]

private theorem convLocallyLpMemLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : LeftSupportedLocallyLp p) (g : LeftSupportedLocallyLp 1) (K : Compacts ℝ) :
    MemLp (fourierConv f g) p (volume.restrict (K : Set ℝ)) := by
  obtain ⟨a, ha⟩ := f.ae_eq_zero_Iio; obtain ⟨b, hb⟩ := g.ae_eq_zero_Iio
  obtain ⟨M₀, hM₀⟩ := K.isCompact.bddAbove
  let M := max (a + b) M₀
  have hmem : MemLp (fourierConv f g) p (volume.restrict (Icc (a + b) M)) :=
    (memLp_fourierConv_Icc_and_eLpNorm_le (f := f) (g := g) (a := a) (b := b) (M := M) ha hb).1
  have hind : (K : Set ℝ).indicator (fourierConv f g) =
      ((K : Set ℝ) ∩ Icc (a + b) M).indicator (fourierConv f g) := by
    ext x; by_cases hxK : x ∈ (K : Set ℝ)
    · by_cases hxab : a + b ≤ x
      · have hxI : x ∈ (K : Set ℝ) ∩ Icc (a + b) M :=
          ⟨hxK, hxab, (hM₀ hxK).trans (le_max_right _ _)⟩
        rw [indicator_of_mem hxK, indicator_of_mem hxI]
      · have hx0 : fourierConv f g x = 0 := by
          rw [fourierConv_def]
          exact leftSupported_convolution_mul_complex_eq_zero_of_le ha hb (not_le.mp hxab).le
        rw [indicator_of_mem hxK, indicator_of_notMem (by simp [hxab]), hx0]
    · rw [indicator_of_notMem hxK, indicator_of_notMem (by simp [hxK])]
  rw [← memLp_indicator_iff_restrict K.isCompact.measurableSet.nullMeasurableSet, hind,
    memLp_indicator_iff_restrict
      (K.isCompact.measurableSet.inter isCompact_Icc.measurableSet).nullMeasurableSet]
  exact hmem.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)

/-- Causal Fourier-type convolution `(f, g) ↦ f * g` on `LeftSupportedLocallyLp p ×
LeftSupportedLocallyLp 1`. -/
def convLocallyLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : LeftSupportedLocallyLp p) (g : LeftSupportedLocallyLp 1) : LeftSupportedLocallyLp p :=
  ⟨LocallyLp.ofMemLp (fourierConv f g) (convLocallyLpMemLp p f g), by
    obtain ⟨a, ha⟩ := f.ae_eq_zero_Iio; obtain ⟨b, hb⟩ := g.ae_eq_zero_Iio
    refine ⟨a + b, ?_⟩
    filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_ofMemLp _ (convLocallyLpMemLp p f g)),
      leftSupported_convolution_mul_complex_ae_eq_zero_Iio ha hb] with x h1 h2
    exact h1.trans h2⟩

theorem coeFn_convLocallyLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : LeftSupportedLocallyLp p) (g : LeftSupportedLocallyLp 1) :
    (convLocallyLp p f g : ℝ → ℂ) =ᵐ[volume] fourierConv f g :=
  LocallyLp.coeFn_ofMemLp _ (convLocallyLpMemLp p f g)

/-- **Local convolution seminorm bound (`\label{Prop:continuity}`)**:
`q_K(f * g) ≤ q_{[a, M-b]}(f) * q_{[b, M-a]}(g)` for `1 ≤ p ≤ ∞`. -/
theorem compactSeminorm_convLocallyLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {f : LeftSupportedLocallyLp p} {g : LeftSupportedLocallyLp 1} {a b M : ℝ}
    (ha : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0)
    (hb : (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio b)] 0)
    (K : Compacts ℝ) (hKM : ∀ x ∈ (K : Set ℝ), x ≤ M) :
    LeftSupportedLocallyLp.compactSeminorm p K (convLocallyLp p f g) ≤
      LeftSupportedLocallyLp.compactSeminorm p ⟨Icc a (M - b), isCompact_Icc⟩ f *
        LeftSupportedLocallyLp.compactSeminorm 1 ⟨Icc b (M - a), isCompact_Icc⟩ g := by
  rw [LeftSupportedLocallyLp.compactSeminorm_apply, LeftSupportedLocallyLp.compactSeminorm_apply,
    LeftSupportedLocallyLp.compactSeminorm_apply,
    eLpNorm_congr_ae (ae_restrict_of_ae (coeFn_convLocallyLp p f g))]
  have hind : (K : Set ℝ).indicator (fourierConv f g) =
      ((K : Set ℝ) ∩ Icc (a + b) M).indicator (fourierConv f g) := by
    ext x; by_cases hxK : x ∈ (K : Set ℝ)
    · by_cases hxab : a + b ≤ x
      · have hxI : x ∈ (K : Set ℝ) ∩ Icc (a + b) M := ⟨hxK, hxab, hKM x hxK⟩
        rw [indicator_of_mem hxK, indicator_of_mem hxI]
      · have hx0 : fourierConv f g x = 0 := by
          rw [fourierConv_def]
          exact leftSupported_convolution_mul_complex_eq_zero_of_le ha hb (not_le.mp hxab).le
        rw [indicator_of_mem hxK, indicator_of_notMem (by simp [hxab]), hx0]
    · rw [indicator_of_notMem hxK, indicator_of_notMem (by simp [hxK])]
  have hle_ind : eLpNorm (fourierConv f g) p (volume.restrict (K : Set ℝ)) ≤
      eLpNorm (fourierConv f g) p (volume.restrict (Icc (a + b) M)) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict K.isCompact.measurableSet.nullMeasurableSet, hind,
      eLpNorm_indicator_eq_eLpNorm_restrict
        (K.isCompact.measurableSet.inter isCompact_Icc.measurableSet).nullMeasurableSet]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)
  have hbound := hle_ind.trans
    (memLp_fourierConv_Icc_and_eLpNorm_le (f := f) (g := g) (a := a) (b := b) (M := M) ha hb).2
  have hfa_lt : eLpNorm (f : ℝ → ℂ) p (volume.restrict (Icc a (M - b))) < ⊤ :=
    (f.toLocallyLp.2 ⟨Icc a (M - b), isCompact_Icc⟩).eLpNorm_lt_top
  have hgb_lt : eLpNorm (g : ℝ → ℂ) 1 (volume.restrict (Icc b (M - a))) < ⊤ :=
    (g.toLocallyLp.2 ⟨Icc b (M - a), isCompact_Icc⟩).eLpNorm_lt_top
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top hfa_lt.ne hgb_lt.ne) hbound).trans_eq
    ENNReal.toReal_mul

/-- Canonical embedding of `LeftSupportedLocallyLp p` ($1 \le p \le \infty$) into the ring of
left-supported distributions $\mathcal{D}'_+(\mathbb{R}, \mathbb{C})$. -/
def toLeftSupportedDist (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : LeftSupportedLocallyLp p) :
    Distribution.LeftSupported :=
  Distribution.LeftSupported.ofLocallyIntegrable f f.toLocallyLp.locallyIntegrable f.ae_eq_zero_Iio

lemma toLeftSupportedDist_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : LeftSupportedLocallyLp p) :
    toLeftSupportedDist p f =
      Distribution.LeftSupported.ofLocallyIntegrable f f.toLocallyLp.locallyIntegrable
        f.ae_eq_zero_Iio := by
  rfl

theorem toLeftSupportedDist_eq_zero_iff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : LeftSupportedLocallyLp p) :
    toLeftSupportedDist p f = 0 ↔ f = 0 := by
  rw [toLeftSupportedDist, Distribution.LeftSupported.ofLocallyIntegrable_eq_zero_iff]
  refine ⟨fun h ↦ LeftSupportedLocallyLp.ext (h.trans (LocallyLp.coeFn_zero (p := p)).symm),
    fun h ↦ h ▸ LocallyLp.coeFn_zero (p := p)⟩

theorem toLeftSupportedDist_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (f g : LeftSupportedLocallyLp p) :
    toLeftSupportedDist p (f + g) = toLeftSupportedDist p f + toLeftSupportedDist p g := by
  have hfg_pt : ∃ a : ℝ, ((f : ℝ → ℂ) + (g : ℝ → ℂ)) =ᵐ[volume.restrict (Iio a)] 0 := by
    obtain ⟨a, ha⟩ := (f + g).ae_eq_zero_Iio; refine ⟨a, ?_⟩
    filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_add f.toLocallyLp g.toLocallyLp), ha]
      with x h1 h2
    exact h1.symm.trans h2
  exact (Distribution.LeftSupported.ofLocallyIntegrable_congr_ae
    (hf := (f + g).toLocallyLp.locallyIntegrable)
    (hg := f.toLocallyLp.locallyIntegrable.add g.toLocallyLp.locallyIntegrable)
    (haf := (f + g).ae_eq_zero_Iio) (hag := hfg_pt)
    (LocallyLp.coeFn_add f.toLocallyLp g.toLocallyLp)).trans
    (Distribution.LeftSupported.ofLocallyIntegrable_add f.toLocallyLp.locallyIntegrable
      g.toLocallyLp.locallyIntegrable f.ae_eq_zero_Iio g.ae_eq_zero_Iio hfg_pt)

theorem toLeftSupportedDist_smul (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℂ) (f : LeftSupportedLocallyLp p) :
    toLeftSupportedDist p (c • f) = c • toLeftSupportedDist p f := by
  have hcf_pt : ∃ a : ℝ, (c • (f : ℝ → ℂ)) =ᵐ[volume.restrict (Iio a)] 0 := by
    obtain ⟨a, ha⟩ := (c • f).ae_eq_zero_Iio; refine ⟨a, ?_⟩
    filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_smul c f.toLocallyLp), ha] with x h1 h2
    exact h1.symm.trans h2
  exact (Distribution.LeftSupported.ofLocallyIntegrable_congr_ae
    (hf := (c • f).toLocallyLp.locallyIntegrable) (hg := f.toLocallyLp.locallyIntegrable.smul c)
    (haf := (c • f).ae_eq_zero_Iio) (hag := hcf_pt)
    (LocallyLp.coeFn_smul c f.toLocallyLp)).trans
    (Distribution.LeftSupported.ofLocallyIntegrable_smul c f.toLocallyLp.locallyIntegrable
      f.ae_eq_zero_Iio hcf_pt)

theorem toLeftSupportedDist_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (toLeftSupportedDist p) := fun f g h ↦ by
  rw [← sub_eq_zero, ← toLeftSupportedDist_eq_zero_iff, sub_eq_add_neg, toLeftSupportedDist_add,
    ← neg_one_smul ℂ g, toLeftSupportedDist_smul, neg_one_smul, ← sub_eq_add_neg, h, sub_self]

theorem toLeftSupportedDist_convLocallyLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : LeftSupportedLocallyLp p) (g : LeftSupportedLocallyLp 1) :
    toLeftSupportedDist p (convLocallyLp p f g) =
      toLeftSupportedDist p f * toLeftSupportedDist 1 g := by
  obtain ⟨a, ha⟩ := f.ae_eq_zero_Iio; obtain ⟨b, hb⟩ := g.ae_eq_zero_Iio
  exact (Distribution.LeftSupported.ofLocallyIntegrable_congr_ae
    (hf := (convLocallyLp p f g).toLocallyLp.locallyIntegrable)
    (hg := locallyIntegrable_leftSupported_convolution_mul_complex
      f.toLocallyLp.locallyIntegrable g.toLocallyLp.locallyIntegrable ha hb)
    (haf := (convLocallyLp p f g).ae_eq_zero_Iio)
    (hag := ⟨a + b, leftSupported_convolution_mul_complex_ae_eq_zero_Iio ha hb⟩)
    (coeFn_convLocallyLp p f g)).trans
    (Distribution.LeftSupported.ofLocallyIntegrable_convolution f.toLocallyLp.locallyIntegrable
      g.toLocallyLp.locallyIntegrable ha hb)

theorem toLeftSupportedDist_shiftLocallyLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (τ : ℝ) (f : LeftSupportedLocallyLp p) :
    toLeftSupportedDist p (shiftLocallyLp p τ f) =
      Distribution.LeftSupported.shift τ (toLeftSupportedDist p f) := by
  have hloc_sh : LocallyIntegrable (fun x : ℝ ↦ f (x - τ)) volume := fun x ↦ by
    obtain ⟨s, hs_nhds, hs_int⟩ := LocallyLp.locallyIntegrable p f.toLocallyLp (x - τ)
    exact ⟨(fun y ↦ y - τ) ⁻¹' s,
      (continuous_sub_right τ).continuousAt.preimage_mem_nhds hs_nhds,
      ((measurePreserving_sub_right volume τ).integrableOn_comp_preimage
        (MeasurableEquiv.subRight τ).measurableEmbedding).mpr hs_int⟩
  exact (Distribution.LeftSupported.ofLocallyIntegrable_congr_ae
    (hf := (shiftLocallyLp p τ f).toLocallyLp.locallyIntegrable) (hg := hloc_sh)
    (haf := (shiftLocallyLp p τ f).ae_eq_zero_Iio)
    (hag := let ⟨a, ha⟩ := f.ae_eq_zero_Iio; ⟨a + τ, ae_zero_shift_sub_right τ ha⟩)
    (coeFn_shiftLocallyLp p τ f)).trans
    (Distribution.LeftSupported.shift_ofLocallyIntegrable τ f.toLocallyLp.locallyIntegrable
      f.ae_eq_zero_Iio).symm

theorem convLocallyLp_comm (f g : LeftSupportedLocallyLp 1) :
    convLocallyLp 1 f g = convLocallyLp 1 g f :=
  toLeftSupportedDist_injective 1 (by
    rw [toLeftSupportedDist_convLocallyLp, toLeftSupportedDist_convLocallyLp, mul_comm])

theorem convLocallyLp_assoc (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : LeftSupportedLocallyLp p) (g h : LeftSupportedLocallyLp 1) :
    convLocallyLp p (convLocallyLp p f g) h = convLocallyLp p f (convLocallyLp 1 g h) :=
  toLeftSupportedDist_injective p (by simp only [toLeftSupportedDist_convLocallyLp, mul_assoc])

private def convOpLocallyLpLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : LeftSupportedLocallyLp 1) :
    LeftSupportedLocallyLp p →ₗ[ℂ] LeftSupportedLocallyLp p where
  toFun f := convLocallyLp p f g
  map_add' f₁ f₂ := toLeftSupportedDist_injective p (by
    simp only [toLeftSupportedDist_convLocallyLp, toLeftSupportedDist_add, add_mul])
  map_smul' c f := toLeftSupportedDist_injective p (by
    simp only [RingHom.id_apply, toLeftSupportedDist_convLocallyLp, toLeftSupportedDist_smul,
      smul_mul_assoc])

/-- Any inductive-limit seminorm `q` on `LeftSupportedLocallyLp p` is dominated on each
fixed-threshold subspace `{f | f = 0 a.e. on Iio a}` by a finite supremum of compact seminorms. -/
theorem exists_finset_compactSeminorm_le_of_isInductiveSeminorm
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Seminorm ℂ (LeftSupportedLocallyLp p))
    (hq : LeftSupportedLocallyLp.IsInductiveSeminorm p q) (a : ℝ) :
    ∃ (s : Finset (Compacts ℝ)) (C : ℝ), 0 ≤ C ∧
      ∀ f : LeftSupportedLocallyLp p, (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0 →
        q f ≤ C * (s.sup (LeftSupportedLocallyLp.compactSeminorm p)) f := by
  let subOut := {h : LeftSupportedLocallyLp p // (h : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0}
  let tOut : TopologicalSpace subOut :=
    TopologicalSpace.induced (fun h : subOut ↦ h.1.toLocallyLp) inferInstance
  let z0 : subOut := ⟨0, ae_restrict_of_ae (LocallyLp.coeFn_zero (p := p))⟩
  have hqa := (LeftSupportedLocallyLp.isInductiveSeminorm_def p q).mp hq a
  have hnhds : {h : subOut | q h.1 < 1} ∈ @nhds subOut tOut z0 :=
    (hqa.tendsto z0).eventually (gt_mem_nhds (by simp [z0]))
  rw [nhds_induced] at hnhds; obtain ⟨W, hW, hWsub⟩ := hnhds
  obtain ⟨V, hV, hVsub⟩ :=
    (WithSeminorms.hasBasis (LocallyLp.withSeminorms_compactSeminorm p)).mem_iff.mp hW
  obtain ⟨s, δ, hδ, rfl⟩ := (SeminormFamily.basisSets_iff (LocallyLp.compactSeminorm p)).mp hV
  refine ⟨s, 2 / δ, by positivity, fun f hf ↦ ?_⟩
  let N := (s.sup (LeftSupportedLocallyLp.compactSeminorm p)) f
  have hN_nn : 0 ≤ N := apply_nonneg _ f
  have hstep : ∀ η : ℝ, 0 < η → q f ≤ (2 / δ) * (N + η) := fun η hη ↦ by
    let c : ℂ := ((δ / (2 * (N + η)) : ℝ) : ℂ)
    have hc_pos : 0 < δ / (2 * (N + η)) := by positivity
    have hcf_mem :
        ((c • f : LeftSupportedLocallyLp p) : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0 := by
      filter_upwards [ae_restrict_of_ae (LocallyLp.coeFn_smul c f.toLocallyLp), hf] with x h1 h2
      change ((c • f).toLocallyLp : ℝ → ℂ) x = 0
      rw [LeftSupportedLocallyLp.toLocallyLp_smul, h1]; simp [h2]
    have hsup_eq : (s.sup (LocallyLp.compactSeminorm p)) (c • f).toLocallyLp = ‖c‖ * N := by
      rw [LeftSupportedLocallyLp.toLocallyLp_smul, map_smul_eq_mul]; dsimp only [N]; congr 1
      refine le_antisymm
        (Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun K hK ↦ ?_)
        (Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun K hK ↦ ?_)
      · rw [← LeftSupportedLocallyLp.compactSeminorm_def p K f]
        exact Seminorm.le_def.mp
          (Finset.le_sup (f := LeftSupportedLocallyLp.compactSeminorm p) hK) f
      · rw [LeftSupportedLocallyLp.compactSeminorm_def p K f]
        exact Seminorm.le_def.mp (Finset.le_sup (f := LocallyLp.compactSeminorm p) hK) f.toLocallyLp
    have hlt : (c • f).toLocallyLp ∈ (s.sup (LocallyLp.compactSeminorm p)).ball 0 δ := by
      rw [Seminorm.mem_ball_zero, hsup_eq, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      calc (δ / (2 * (N + η))) * N ≤ (δ / (2 * (N + η))) * (N + η) :=
            mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
        _ = δ / 2 := by field_simp [show N + η ≠ 0 by linarith]
        _ < δ := by linarith
    have hqcf : q (c • f) < 1 := @hWsub ⟨c • f, hcf_mem⟩ (hVsub hlt)
    rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le] at hqcf
    calc q f = (2 * (N + η) / δ) * ((δ / (2 * (N + η))) * q f) := by
          field_simp [hδ.ne', show N + η ≠ 0 by linarith]
      _ ≤ (2 * (N + η) / δ) * 1 := mul_le_mul_of_nonneg_left hqcf.le (by positivity)
      _ = (2 / δ) * (N + η) := by ring
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 := hstep (ε / (2 / δ)) (div_pos hε (by positivity))
  have h2 : (2 / δ) * (N + ε / (2 / δ)) = (2 / δ) * N + ε := by field_simp [hδ.ne']
  linarith

private lemma ae_zero_sub_lp {p : ℝ≥0∞} {a : ℝ} {f g : LeftSupportedLocallyLp p}
    (hf : (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0)
    (hg : (g : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0) :
    ((f - g : LeftSupportedLocallyLp p) : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0 := by
  have hneg : ((-g : LeftSupportedLocallyLp p) : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0 := by
    have h1 := LeftSupportedLocallyLp.ae_zero_smul (-1 : ℂ) hg; simpa [neg_one_smul] using h1
  simpa [sub_eq_add_neg, min_self] using LeftSupportedLocallyLp.ae_zero_add hf hneg

/-- **Continuous convolution operator (`\label{Prop:continuity}`)**:
`R_g : f ↦ f * g` on `LeftSupportedLocallyLp p` ($1 \le p \le \infty$). -/
def convOpLocallyLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : LeftSupportedLocallyLp 1) :
    LeftSupportedLocallyLp p →L[ℂ] LeftSupportedLocallyLp p where
  toLinearMap := convOpLocallyLpLM p g
  cont := LeftSupportedLocallyLp.continuous_linearMap_of_stagewise p (convOpLocallyLpLM p g)
    fun a ↦ by
      let subIn := {f : LeftSupportedLocallyLp p // (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0}
      let tIn : TopologicalSpace subIn :=
        TopologicalSpace.induced (fun f : subIn ↦ f.1.toLocallyLp) inferInstance
      rw [continuous_iff_continuousAt]; intro f₀
      change Tendsto (fun f : subIn ↦ convLocallyLp p f.1 g) (@nhds subIn tIn f₀)
        (𝓝 (convLocallyLp p f₀.1 g))
      obtain ⟨b, hb⟩ := g.ae_eq_zero_Iio
      rw [(LeftSupportedLocallyLp.withSeminorms p).tendsto_nhds]; intro q ε hε
      obtain ⟨s, C, hC0, hq_le⟩ :=
        exists_finset_compactSeminorm_le_of_isInductiveSeminorm p q.1 q.2 (a + b)
      have hK_bound : ∀ K : Compacts ℝ, ∃ (K' : Compacts ℝ) (Cg : ℝ), 0 ≤ Cg ∧
          ∀ f : LeftSupportedLocallyLp p, (f : ℝ → ℂ) =ᵐ[volume.restrict (Iio a)] 0 →
            LeftSupportedLocallyLp.compactSeminorm p K (convLocallyLp p f g) ≤
              Cg * LeftSupportedLocallyLp.compactSeminorm p K' f := fun K ↦ by
        obtain ⟨M₀, hM₀⟩ := K.isCompact.bddAbove; let M := max (a + b) M₀
        refine ⟨⟨Icc a (M - b), isCompact_Icc⟩,
          LeftSupportedLocallyLp.compactSeminorm 1 ⟨Icc b (M - a), isCompact_Icc⟩ g,
          apply_nonneg _ g, fun f hf ↦ (compactSeminorm_convLocallyLp_le p hf hb K
            (fun x hx ↦ (hM₀ hx).trans (le_max_right _ _))).trans (by rw [mul_comm])⟩
      choose K' Cg hCg0 hK_le using hK_bound
      let Ctot := C * (∑ K ∈ s, Cg K) + 1
      have hCtot : 0 < Ctot := by
        have h0 : 0 ≤ C * ∑ K ∈ s, Cg K := mul_nonneg hC0 (Finset.sum_nonneg fun K _ ↦ hCg0 K)
        linarith
      let semIn : LocallyLp p → ℝ := fun u ↦ ∑ K ∈ s, LocallyLp.compactSeminorm p (K' K) u
      have hopen : {u : LocallyLp p | semIn (u - f₀.1.toLocallyLp) < ε / Ctot} ∈
          𝓝 f₀.1.toLocallyLp := by
        have hcont_sub : Continuous (fun u : LocallyLp p ↦ semIn (u - f₀.1.toLocallyLp)) :=
          continuous_finsetSum s fun K _ ↦
            ((LocallyLp.withSeminorms_compactSeminorm p).continuous_seminorm (K' K)).comp
              (continuous_id.sub continuous_const)
        have h0 : semIn (f₀.1.toLocallyLp - f₀.1.toLocallyLp) = 0 := by
          dsimp only [semIn]; rw [sub_self]
          exact Finset.sum_eq_zero fun K _ ↦ map_zero (LocallyLp.compactSeminorm p (K' K))
        exact (hcont_sub.tendsto f₀.1.toLocallyLp).eventually
          (gt_mem_nhds (by rw [h0]; exact div_pos hε hCtot))
      rw [nhds_induced]; refine ⟨_, hopen, fun f hf ↦ ?_⟩
      simp only [mem_preimage, mem_ofPred_eq, LeftSupportedLocallyLp.inductiveSeminormFamily_apply]
        at hf ⊢
      have hdiff_mem := ae_zero_sub_lp f.2 f₀.2
      have hae_diff :
          (convLocallyLp p (f.1 - f₀.1) g : ℝ → ℂ) =ᵐ[volume.restrict (Iio (a + b))] 0 := by
        filter_upwards [ae_restrict_of_ae (coeFn_convLocallyLp p (f.1 - f₀.1) g),
          leftSupported_convolution_mul_complex_ae_eq_zero_Iio hdiff_mem hb] with x hx1 hx2
        exact hx1.trans hx2
      have hsup_le : (s.sup (LeftSupportedLocallyLp.compactSeminorm p))
            (convLocallyLp p (f.1 - f₀.1) g) ≤
          ∑ K ∈ s, LeftSupportedLocallyLp.compactSeminorm p K (convLocallyLp p (f.1 - f₀.1) g) :=
        Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
          fun K hK ↦ Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ _) hK
      have hsum_le : (∑ K ∈ s, LeftSupportedLocallyLp.compactSeminorm p K
            (convLocallyLp p (f.1 - f₀.1) g)) ≤
          (∑ K ∈ s, Cg K) * semIn (f.1.toLocallyLp - f₀.1.toLocallyLp) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun K hK ↦ (hK_le K (f.1 - f₀.1) hdiff_mem).trans ?_
        rw [LeftSupportedLocallyLp.compactSeminorm_def, LeftSupportedLocallyLp.toLocallyLp_sub]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun K ↦ LocallyLp.compactSeminorm p (K' K) (f.1.toLocallyLp - f₀.1.toLocallyLp))
          (fun _ _ ↦ apply_nonneg _ _) hK) (hCg0 K)
      rw [show convLocallyLp p f.1 g - convLocallyLp p f₀.1 g = convLocallyLp p (f.1 - f₀.1) g from
        (map_sub (convOpLocallyLpLM p g) f.1 f₀.1).symm]
      calc q.1 (convLocallyLp p (f.1 - f₀.1) g)
          ≤ C * (s.sup (LeftSupportedLocallyLp.compactSeminorm p))
              (convLocallyLp p (f.1 - f₀.1) g) := hq_le _ hae_diff
        _ ≤ C * ((∑ K ∈ s, Cg K) * semIn (f.1.toLocallyLp - f₀.1.toLocallyLp)) :=
            mul_le_mul_of_nonneg_left (hsup_le.trans hsum_le) hC0
        _ ≤ Ctot * semIn (f.1.toLocallyLp - f₀.1.toLocallyLp) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith)
              (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
        _ < Ctot * (ε / Ctot) := mul_lt_mul_of_pos_left hf hCtot
        _ = ε := mul_div_cancel₀ _ hCtot.ne'

@[simp, grind =]
theorem convOpLocallyLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : LeftSupportedLocallyLp 1) (f : LeftSupportedLocallyLp p) :
    convOpLocallyLp p g f = convLocallyLp p f g := by rfl

theorem convOpLocallyLp_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (g₁ g₂ : LeftSupportedLocallyLp 1) :
    convOpLocallyLp p (g₁ + g₂) = convOpLocallyLp p g₁ + convOpLocallyLp p g₂ := by
  apply ContinuousLinearMap.ext; intro f
  exact toLeftSupportedDist_injective p (by
    change toLeftSupportedDist p (convLocallyLp p f (g₁ + g₂)) =
      toLeftSupportedDist p (convLocallyLp p f g₁ + convLocallyLp p f g₂)
    simp only [toLeftSupportedDist_convLocallyLp, toLeftSupportedDist_add, mul_add])

theorem convOpLocallyLp_smul (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℂ) (g : LeftSupportedLocallyLp 1) :
    convOpLocallyLp p (c • g) = c • convOpLocallyLp p g := by
  apply ContinuousLinearMap.ext; intro f
  exact toLeftSupportedDist_injective p (by
    change toLeftSupportedDist p (convLocallyLp p f (c • g)) =
      toLeftSupportedDist p (c • convLocallyLp p f g)
    simp only [toLeftSupportedDist_convLocallyLp, toLeftSupportedDist_smul, mul_smul_comm])

theorem convOpLocallyLp_comp (p : ℝ≥0∞) [Fact (1 ≤ p)] (g₁ g₂ : LeftSupportedLocallyLp 1) :
    (convOpLocallyLp p g₁).comp (convOpLocallyLp p g₂) =
      convOpLocallyLp p (convLocallyLp 1 g₁ g₂) := by
  apply ContinuousLinearMap.ext; intro f
  exact toLeftSupportedDist_injective p (by
    change toLeftSupportedDist p (convLocallyLp p (convLocallyLp p f g₂) g₁) =
      toLeftSupportedDist p (convLocallyLp p f (convLocallyLp 1 g₁ g₂))
    simp only [toLeftSupportedDist_convLocallyLp]; ring)

theorem commute_convOpLocallyLp_shiftLocallyLp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : LeftSupportedLocallyLp 1) (τ : ℝ) :
    (convOpLocallyLp p g).comp (shiftLocallyLp p τ) =
      (shiftLocallyLp p τ).comp (convOpLocallyLp p g) := by
  apply ContinuousLinearMap.ext; intro f
  exact toLeftSupportedDist_injective p (by
    change toLeftSupportedDist p (convLocallyLp p (shiftLocallyLp p τ f) g) =
      toLeftSupportedDist p (shiftLocallyLp p τ (convLocallyLp p f g))
    simp only [toLeftSupportedDist_convLocallyLp, toLeftSupportedDist_shiftLocallyLp,
      Distribution.LeftSupported.shift_mul])

/-- **Integral-domain injectivity (`\label{Prop:E_integral_domain}`)**: `f * g = 0` in
`LeftSupportedLocallyLp p` implies `f = 0` or `g = 0`. -/
theorem convLocallyLp_eq_zero_iff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : LeftSupportedLocallyLp p) (g : LeftSupportedLocallyLp 1) :
    convLocallyLp p f g = 0 ↔ f = 0 ∨ g = 0 := by
  rw [← toLeftSupportedDist_eq_zero_iff p, toLeftSupportedDist_convLocallyLp, mul_eq_zero,
    toLeftSupportedDist_eq_zero_iff p, toLeftSupportedDist_eq_zero_iff 1]

/-- **Injectivity of convolution operators (`\label{Prop:E_integral_domain}`)**: for every
nonzero kernel `g : LeftSupportedLocallyLp 1`, `convOpLocallyLp p g` is injective. -/
theorem convOpLocallyLp_injective (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {g : LeftSupportedLocallyLp 1} (hg : g ≠ 0) :
    Function.Injective (convOpLocallyLp p g) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  rw [convOpLocallyLp_apply, convLocallyLp_eq_zero_iff] at hf
  exact hf.resolve_right hg

end Papers.arxiv_2608_00021

end
