module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Poland, Gordon Rogelberg, "Maximally
   heavy dynamics in the causal diamond", arXiv:2603.28853 (v1),
   https://arxiv.org/abs/2603.28853v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.DiracProba
public import Papers.arxiv_2603_28853.Defs

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Papers.arxiv_2603_28853.ProkhorovAndTightness
import Papers.arxiv_2603_28853.SelfDualMoments
import Papers.arxiv_2603_28853.TorusAsymptotics

/-!
# Classical Measures: Compact Support, $\mathbf{V}_4$-Invariance, and Symmetrization

This module formalizes compact support on $\mathcal{D} = [0, \sqrt{2}]^2$ and Klein four-group
$\mathbf{V}_4$ invariance of every weak limit of rescaled OPE measures, existence of classical
measures for heavying sequences, the continuous fundamental-domain projection
$\pi_{\mathbf{F}}$, and the $\mathbf{V}_4$-orbit symmetrization bijection
$\mathcal{P}(\mathcal{D})^G \simeq \mathcal{P}(\mathbf{F})$ from Section 3.2 (and Appendix C) of
Poland and Rogelberg, `arXiv:2603.28853v1`, under standard Lean axioms.

## Main declarations

- `support_nonneg_of_tendsto`, `mgf_fst_le_of_tendsto`, `chiral_symm_of_tendsto`,
  `reflChiral_symm_of_tendsto`, `support_subset_classicalSquare_of_tendsto`,
  `isClassicalMeasure_of_tendsto`, `IsMaximallyHeavyObservable.isClassicalMeasure`,
  `exists_classical_measure`: compact support in $[0, \sqrt{2}]^2$ and $\mathbf{V}_4$-invariance
  of classical measures.
- `projFundamentalDomain`, `symmetrizeClassical`, `isClassicalMeasure_symmetrizeClassical`,
  `symmetrizeClassical_map_projFundamentalDomain`, `map_projFundamentalDomain_symmetrizeClassical`,
  `exists_unique_symmetrizeClassical_of_isClassicalMeasure`,
  `classicalMeasureEquivFundamentalDomain`, `symmetrizeDirac`: fundamental-domain projection and
  $\mathbf{V}_4$-orbit symmetrization bijection.

## Source correspondence

- `\label{prop:compactsupport}`, `\label{thm:maxheavy}`:
  `support_subset_classicalSquare_of_tendsto`, `isClassicalMeasure_of_tendsto`,
  `IsMaximallyHeavyObservable.isClassicalMeasure`, `exists_classical_measure`.
- `\label{classicalmeasures}` (Sec. 3.2.1): `projFundamentalDomain`, `symmetrizeClassical`,
  `classicalMeasureEquivFundamentalDomain`, `symmetrizeDirac`.
-/

public section

namespace Papers.arxiv_2603_28853

open BoundedContinuousFunction Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

/-! ### 1. Compact support and Klein four-group symmetry of classical measures -/

/-- Any weak limit of a subsequence of rescaled OPE measures is supported in $\mathbb{R}^2_+$. -/
theorem support_nonneg_of_tendsto {H : HeavyingSequence} {φ : ℕ → ℕ}
    {ν : ProbabilityMeasure R2}
    (htend : Tendsto (fun k ↦ (H.corr (φ k)).rescaledMeasure) atTop (𝓝 ν)) :
    (ν : Measure R2) NonnegQuadrantᶜ = 0 := by
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto htend
    isClosed_nonnegQuadrant.isOpen_compl
  have hzero : Filter.liminf (fun k ↦ ((H.corr (φ k)).rescaledMeasure : Measure R2)
      NonnegQuadrantᶜ) atTop = 0 := by
    simp_rw [(H.corr _).rescaledMeasure_support_nonneg]; exact liminf_const 0
  rw [hzero] at hlim
  exact le_antisymm hlim bot_le

/-- Exponential moment generating bound $\int e^{c \eta_0} \, d\nu(\boldsymbol{\eta}) \le
e^{\sqrt{2} c}$ for every $c > 0$ on any weak limit $\nu$ (`\label{prop:compactsupport}`). -/
theorem mgf_fst_le_of_tendsto {H : HeavyingSequence} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ν : ProbabilityMeasure R2}
    (htend : Tendsto (fun k ↦ (H.corr (φ k)).rescaledMeasure) atTop (𝓝 ν))
    {c : ℝ} (hc : 0 < c) :
    (∫⁻ η : R2, ENNReal.ofReal (Real.exp (c * η 0)) ∂(ν : Measure R2)) ≤
      ENNReal.ofReal (Real.exp (Real.sqrt 2 * c)) := by
  let f : ℕ → R2 →ᵇ ℝ := fun N ↦
    { toFun := fun η ↦ min (Real.exp (c * η 0)) (Real.exp (c * (N : ℝ)))
      continuous_toFun :=
        (Real.continuous_exp.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).min
          continuous_const
      map_bounded' := ⟨2 * Real.exp (c * (N : ℝ)), fun x y ↦ by
        rw [Real.dist_eq]
        have hx0 : 0 ≤ min (Real.exp (c * x 0)) (Real.exp (c * (N : ℝ))) :=
          le_min (Real.exp_pos _).le (Real.exp_pos _).le
        have hy0 : 0 ≤ min (Real.exp (c * y 0)) (Real.exp (c * (N : ℝ))) :=
          le_min (Real.exp_pos _).le (Real.exp_pos _).le
        have hx1 := min_le_right (Real.exp (c * x 0)) (Real.exp (c * (N : ℝ)))
        have hy1 := min_le_right (Real.exp (c * y 0)) (Real.exp (c * (N : ℝ)))
        rw [abs_le]; constructor <;> linarith⟩ }
  have hf_int (μ : ProbabilityMeasure R2) (N : ℕ) : Integrable (f N) (μ : Measure R2) := by
    refine (integrable_const (Real.exp (c * (N : ℝ)))).mono'
      (f N).continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun η ↦ ?_)
    have hnn : 0 ≤ f N η := le_min (Real.exp_pos _).le (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn]
    exact min_le_right _ _
  have htrunc (N : ℕ) : (∫ η : R2, f N η ∂(ν : Measure R2)) ≤ Real.exp (Real.sqrt 2 * c) := by
    have hweak : Tendsto (fun k ↦ ∫ η : R2, f N η ∂((H.corr (φ k)).rescaledMeasure : Measure R2))
        atTop (𝓝 (∫ η : R2, f N η ∂(ν : Measure R2))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htend) (f N)
    obtain ⟨r, hr_bigO, hr_ev⟩ := (H.subseq φ hφ).mgfRescaled_asymptotic_le hc.le le_rfl
    have hr_zero : Tendsto r atTop (𝓝 0) := hr_bigO.trans_tendsto
      ((tendsto_inv_atTop_zero.comp (H.dim_tendsto.comp hφ.tendsto_atTop)).congr fun k ↦
        (one_div _).symm)
    have hexp_lim : Tendsto (fun k ↦ Real.exp (Real.sqrt 2 * (c + 0) + r k)) atTop
        (𝓝 (Real.exp (Real.sqrt 2 * c))) := by
      have harg : Tendsto (fun k ↦ Real.sqrt 2 * c + r k) atTop (𝓝 (Real.sqrt 2 * c + 0)) :=
        tendsto_const_nhds.add hr_zero
      rw [add_zero] at harg
      exact (Real.continuous_exp.continuousAt.tendsto.comp harg).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [add_zero]
    have hc_lt : ∀ᶠ k in atTop, c < H.dim (φ k) * sMax :=
      ((H.dim_tendsto.comp hφ.tendsto_atTop).eventually_gt_atTop (c / sMax)).mono
        fun k hk ↦ (div_lt_iff₀ sMax_pos).mp hk
    have hc_ev : ∀ᶠ k in atTop,
        ∫ η : R2, f N η ∂((H.corr (φ k)).rescaledMeasure : Measure R2) ≤
          Real.exp (Real.sqrt 2 * (c + 0) + r k) := by
      filter_upwards [hr_ev, hc_lt] with k hk_mgf hk_c
      have hint_e : Integrable (fun η : R2 ↦ Real.exp ⟪vec2 c 0, η⟫_ℝ)
          ((H.corr (φ k)).rescaledMeasure : Measure R2) :=
        (H.corr (φ k)).integrable_exp_inner_rescaledMeasure (by simpa using hk_c)
          (by simpa using mul_pos (H.dim_pos (φ k)) sMax_pos)
      have hle_mgf : (∫ η : R2, f N η ∂((H.corr (φ k)).rescaledMeasure : Measure R2)) ≤
          (H.corr (φ k)).mgfRescaled (vec2 c 0) := by
        rw [CrossingCorrelator.mgfRescaled_def]
        refine integral_mono (hf_int ((H.corr (φ k)).rescaledMeasure) N) hint_e fun η ↦ ?_
        calc f N η ≤ Real.exp (c * η 0) := min_le_left _ _
          _ = Real.exp ⟪vec2 c 0, η⟫_ℝ := by simp [r2_inner_eq]
      exact hle_mgf.trans hk_mgf
    exact le_of_tendsto_of_tendsto hweak hexp_lim hc_ev
  let g : ℕ → R2 → ℝ≥0∞ := fun N η ↦ ENNReal.ofReal (f N η)
  have hg_meas (N : ℕ) : Measurable (g N) := (f N).continuous.measurable.ennreal_ofReal
  have hg_mono : Monotone g := fun M N hMN η ↦ ENNReal.ofReal_le_ofReal
    (min_le_min le_rfl (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hMN) hc.le)))
  have hg_tend (η : R2) : Tendsto (fun N ↦ g N η) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (c * η 0)))) := by
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (η 0)) fun N hN ↦ ?_
    have hηN : η 0 ≤ (N : ℝ) := (Nat.le_ceil (η 0)).trans (Nat.cast_le.mpr hN)
    dsimp only [g, f, BoundedContinuousFunction.coe_mk]
    rw [min_eq_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hηN hc.le))]
  have ht_lin := lintegral_tendsto_of_tendsto_of_monotone (μ := (ν : Measure R2))
    (fun N ↦ (hg_meas N).aemeasurable)
    (Filter.Eventually.of_forall fun η M N hMN ↦ hg_mono hMN η)
    (Filter.Eventually.of_forall hg_tend)
  refine le_of_tendsto ht_lin (Filter.Eventually.of_forall fun N ↦ ?_)
  have hof : (∫⁻ η : R2, g N η ∂(ν : Measure R2)) =
      ENNReal.ofReal (∫ η : R2, f N η ∂(ν : Measure R2)) :=
    (ofReal_integral_eq_lintegral_ofReal (hf_int ν N)
      (Filter.Eventually.of_forall fun _ ↦ le_min (Real.exp_pos _).le (Real.exp_pos _).le)).symm
  exact hof ▸ ENNReal.ofReal_le_ofReal (htrunc N)

/-- Chiral symmetry $\mathcal{C}_\sharp \nu = \nu$ of any weak limit of rescaled OPE measures. -/
theorem chiral_symm_of_tendsto {H : HeavyingSequence} {φ : ℕ → ℕ} {ν : ProbabilityMeasure R2}
    (htend : Tendsto (fun k ↦ (H.corr (φ k)).rescaledMeasure) atTop (𝓝 ν)) :
    (ν : Measure R2).map chiralSwap = (ν : Measure R2) := by
  have hmap : Tendsto (fun k ↦ ((H.corr (φ k)).rescaledMeasure).map chiralSwap)
      atTop (𝓝 (ν.map chiralSwap)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ htend continuous_chiralSwap
  have heq : (fun k ↦ ((H.corr (φ k)).rescaledMeasure).map chiralSwap) =
      fun k ↦ (H.corr (φ k)).rescaledMeasure := by
    ext1 k; apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, (H.corr (φ k)).rescaledMeasure_chiral]
  rw [heq] at hmap
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hmap htend)

/-- Composite reflection symmetry $(\mathcal{R}\mathcal{C})_\sharp \nu = \nu$ of any weak limit
of rescaled OPE measures, via `TorusAsymptotics` (`\label{thm:maxheavy}`). -/
theorem reflChiral_symm_of_tendsto {H : HeavyingSequence} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ν : ProbabilityMeasure R2}
    (htend : Tendsto (fun k ↦ (H.corr (φ k)).rescaledMeasure) atTop (𝓝 ν)) :
    (ν : Measure R2).map reflChiral = (ν : Measure R2) := by
  have hrc : Tendsto (fun k ↦ ((H.corr (φ k)).rescaledMeasure).map reflChiral)
      atTop (𝓝 (ν.map reflChiral)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ htend continuous_reflChiral
  suffices hcf : charFunClassicalMap (ν.map reflChiral) = charFunClassicalMap ν from
    congrArg ProbabilityMeasure.toMeasure (charFunClassicalMap_injective hcf)
  ext t
  simp only [charFunClassicalMap_apply]
  have h1 : Tendsto (fun k ↦ (H.corr (φ k)).charFunRescaled t) atTop
      (𝓝 (charFunClassical ν t)) := by
    simpa only [CrossingCorrelator.charFunRescaled_eq_charFun, charFunClassical_eq_charFun] using
      (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp htend) ((2 * Real.pi) • t)
  have h2 : Tendsto (fun k ↦ (H.corr (φ k)).charFunRescaled t -
      charFunClassical ((H.corr (φ k)).rescaledMeasure.map reflChiral) t) atTop (𝓝 0) :=
    (H.charFunRescaled_sub_reflChiral_tendsto_zero t).comp hφ.tendsto_atTop
  have h3 : Tendsto (fun k ↦ charFunClassical ((H.corr (φ k)).rescaledMeasure.map reflChiral) t)
      atTop (𝓝 (charFunClassical ν t)) := by simpa using h1.sub h2
  have h4 : Tendsto (fun k ↦ charFunClassical ((H.corr (φ k)).rescaledMeasure.map reflChiral) t)
      atTop (𝓝 (charFunClassical (ν.map reflChiral) t)) := by
    simpa only [charFunClassical_eq_charFun] using
      (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hrc) ((2 * Real.pi) • t)
  exact tendsto_nhds_unique h4 h3

/-- **Compact support (`\label{prop:compactsupport}`)**: every weak limit $\nu$ of a subsequence
of rescaled OPE measures satisfies $\mathrm{supp}(\nu) \subseteq \mathcal{D} = [0, \sqrt{2}]^2$. -/
theorem support_subset_classicalSquare_of_tendsto {H : HeavyingSequence} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {ν : ProbabilityMeasure R2}
    (htend : Tendsto (fun k ↦ (H.corr (φ k)).rescaledMeasure) atTop (𝓝 ν)) :
    (ν : Measure R2) ClassicalSquareᶜ = 0 := by
  have hnn : (ν : Measure R2) NonnegQuadrantᶜ = 0 := support_nonneg_of_tendsto htend
  have hδ (δ : ℝ) (hδ_pos : 0 < δ) : (ν : Measure R2) {η : R2 | Real.sqrt 2 + δ ≤ η 0} = 0 := by
    let S : Set R2 := {η : R2 | Real.sqrt 2 + δ ≤ η 0}
    have hreal_le (c : ℝ) (hc : 0 < c) : ((ν : Measure R2) S).toReal ≤ Real.exp (-c * δ) := by
      have hmk := mul_meas_ge_le_lintegral₀ (μ := (ν : Measure R2))
        (by fun_prop : Measurable fun η : R2 ↦ ENNReal.ofReal (Real.exp (c * η 0))).aemeasurable
        (ENNReal.ofReal (Real.exp (c * (Real.sqrt 2 + δ))))
      have hsub : S ⊆ {η : R2 | ENNReal.ofReal (Real.exp (c * (Real.sqrt 2 + δ))) ≤
          ENNReal.ofReal (Real.exp (c * η 0))} := fun η hη ↦
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hη hc.le))
      have hmul_real : Real.exp (c * (Real.sqrt 2 + δ)) * ((ν : Measure R2) S).toReal ≤
          Real.exp (Real.sqrt 2 * c) := by
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
          ((mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
            (hmk.trans (mgf_fst_le_of_tendsto hφ htend hc)))
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
          ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr
      calc ((ν : Measure R2) S).toReal
          ≤ Real.exp (Real.sqrt 2 * c) / Real.exp (c * (Real.sqrt 2 + δ)) :=
            (le_div_iff₀' (Real.exp_pos _)).mpr hmul_real
        _ = Real.exp (-c * δ) := by rw [← Real.exp_sub]; congr 1; ring
    have ht : Tendsto (fun c : ℝ ↦ Real.exp (-c * δ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (by
        simpa [neg_mul] using tendsto_neg_atBot_iff.mpr (tendsto_id.atTop_mul_const hδ_pos))
    have hzero : ((ν : Measure R2) S).toReal = 0 := le_antisymm
      (ge_of_tendsto ht ((eventually_gt_atTop (0 : ℝ)).mono fun c hc ↦ hreal_le c hc))
      ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right (measure_ne_top _ S)
  have hgt0 : (ν : Measure R2) {η : R2 | Real.sqrt 2 < η 0} = 0 := by
    have heq : {η : R2 | Real.sqrt 2 < η 0} =
        ⋃ m : ℕ, {η : R2 | Real.sqrt 2 + ((m : ℝ) + 1)⁻¹ ≤ η 0} := by
      ext η; rw [Set.mem_iUnion]
      change Real.sqrt 2 < η 0 ↔ ∃ m : ℕ, Real.sqrt 2 + ((m : ℝ) + 1)⁻¹ ≤ η 0
      refine ⟨fun hlt ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        rw [one_div] at hm; exact ⟨m, by linarith⟩
      · have : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
        linarith
    rw [heq]; exact measure_iUnion_null fun m ↦ hδ _ (by positivity)
  have hgt1 : (ν : Measure R2) {η : R2 | Real.sqrt 2 < η 1} = 0 := by
    rw [← chiral_symm_of_tendsto htend, Measure.map_apply measurable_chiralSwap
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).measurableSet]
    simpa [chiralSwap_one_coord] using hgt0
  have hsub : ClassicalSquareᶜ ⊆
      NonnegQuadrantᶜ ∪ ({η : R2 | Real.sqrt 2 < η 0} ∪ {η : R2 | Real.sqrt 2 < η 1}) := by
    intro η hη
    by_cases hq : η ∈ NonnegQuadrant
    · rw [mem_nonnegQuadrant_iff] at hq; right; by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
      exact hη (mem_classicalSquare_iff.mpr ⟨⟨hq.1, hcon.1⟩, ⟨hq.2, hcon.2⟩⟩)
    · exact Or.inl hq
  exact measure_mono_null hsub (measure_union_null_iff.mpr ⟨hnn, measure_union_null hgt0 hgt1⟩)

/-- **Structure of classical measures (`\label{thm:maxheavy}`)**: every weak limit of a
subsequence of rescaled OPE measures belongs to $\mathcal{P}(\mathcal{D})^G$, i.e. satisfies
`IsClassicalMeasure`. -/
theorem isClassicalMeasure_of_tendsto {H : HeavyingSequence} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ν : ProbabilityMeasure R2}
    (htend : Tendsto (fun k ↦ (H.corr (φ k)).rescaledMeasure) atTop (𝓝 ν)) :
    IsClassicalMeasure ν := by
  rw [isClassicalMeasure_iff]
  have hcomp : reflR = chiralSwap ∘ reflChiral := funext fun p ↦ by ext i; fin_cases i <;> simp
  have hrefl : (ν : Measure R2).map reflR = (ν : Measure R2) := by
    rw [hcomp, ← Measure.map_map measurable_chiralSwap measurable_reflChiral,
      reflChiral_symm_of_tendsto hφ htend, chiral_symm_of_tendsto htend]
  exact ⟨support_subset_classicalSquare_of_tendsto hφ htend, hrefl, chiral_symm_of_tendsto htend⟩

/-- Every maximally heavy observable under Regularization II satisfies `IsClassicalMeasure`. -/
theorem IsMaximallyHeavyObservable.isClassicalMeasure {H : HeavyingSequence}
    {ν : ProbabilityMeasure R2}
    (hν : IsMaximallyHeavyObservable H (rescaledMeasureReg H.dim) ν) :
    IsClassicalMeasure ν := by
  obtain ⟨φ, hφ, htend⟩ :=
    (isMaximallyHeavyObservable_iff_subseq H (rescaledMeasureReg H.dim) ν).mp hν
  refine isClassicalMeasure_of_tendsto (H := H) hφ ?_
  exact htend.congr fun k ↦ by
    dsimp only [Function.comp_apply]
    rw [Regularization.regulatedSeq_apply, rescaledMeasureReg_map]

/-- **Existence of classical measures**: every heavying sequence has a maximally heavy classical
measure accumulation point. -/
theorem exists_classical_measure (H : HeavyingSequence) :
    ∃ ν : ProbabilityMeasure R2,
      IsMaximallyHeavyObservable H (rescaledMeasureReg H.dim) ν ∧ IsClassicalMeasure ν := by
  obtain ⟨ν, hν⟩ :=
    (isGoodRegularization_rescaledMeasureReg H.dim).exists_isMaximallyHeavyObservable H
  exact ⟨ν, hν, hν.isClassicalMeasure⟩

/-! ### 2. Fundamental domain projection and Klein four-group symmetrization -/

/-- Continuous canonical projection $\pi_{\mathbf{F}} : \mathbb{R}^2 \to \mathbb{R}^2$ mapping
$\mathcal{D} = [0, \sqrt{2}]^2$ onto the triangular fundamental domain $\mathbf{F}$ as a selector
for `KleinFour` orbits. -/
noncomputable def projFundamentalDomain (p : R2) : R2 :=
  vec2 (min (min (p 0) (p 1)) (Real.sqrt 2 - max (p 0) (p 1)))
    (min (max (p 0) (p 1)) (Real.sqrt 2 - min (p 0) (p 1)))

theorem projFundamentalDomain_def (p : R2) :
    projFundamentalDomain p =
      vec2 (min (min (p 0) (p 1)) (Real.sqrt 2 - max (p 0) (p 1)))
        (min (max (p 0) (p 1)) (Real.sqrt 2 - min (p 0) (p 1))) := by rfl

theorem continuous_projFundamentalDomain : Continuous projFundamentalDomain := by
  rw [show projFundamentalDomain = fun p : R2 ↦
      vec2 (min (min (p 0) (p 1)) (Real.sqrt 2 - max (p 0) (p 1)))
        (min (max (p 0) (p 1)) (Real.sqrt 2 - min (p 0) (p 1))) from
      funext projFundamentalDomain_def]
  exact Continuous.vec2_mk
    (((PiLp.continuous_apply 2 _ 0).min (PiLp.continuous_apply 2 _ 1)).min
      (continuous_const.sub ((PiLp.continuous_apply 2 _ 0).max (PiLp.continuous_apply 2 _ 1))))
    (((PiLp.continuous_apply 2 _ 0).max (PiLp.continuous_apply 2 _ 1)).min
      (continuous_const.sub ((PiLp.continuous_apply 2 _ 0).min (PiLp.continuous_apply 2 _ 1))))

theorem measurable_projFundamentalDomain : Measurable projFundamentalDomain :=
  continuous_projFundamentalDomain.measurable

/-- Every point $p \in \mathbb{R}^2$ is mapped by some element of `KleinFour` to
`projFundamentalDomain p`. -/
theorem exists_kleinFour_smul_eq_projFundamentalDomain (p : R2) :
    ∃ g : KleinFour, g • p = projFundamentalDomain p := by
  rw [projFundamentalDomain_def]
  set a := min (p 0) (p 1); set b := max (p 0) (p 1)
  rcases le_total (a + b) (Real.sqrt 2) with hsum | hsum
  · rw [min_eq_left (by linarith : a ≤ Real.sqrt 2 - b),
      min_eq_left (by linarith : b ≤ Real.sqrt 2 - a)]
    rcases le_total (p 0) (p 1) with hle | hle
    · exact ⟨.id, by rw [r2_ext_iff]; simp [a, b, min_eq_left hle, max_eq_right hle]⟩
    · exact ⟨.chiral, by rw [r2_ext_iff]; simp [a, b, min_eq_right hle, max_eq_left hle]⟩
  · rw [min_eq_right (by linarith : Real.sqrt 2 - b ≤ a),
      min_eq_right (by linarith : Real.sqrt 2 - a ≤ b)]
    rcases le_total (p 0) (p 1) with hle | hle
    · exact ⟨.refl, by rw [r2_ext_iff]; simp [a, b, min_eq_left hle, max_eq_right hle]⟩
    · exact ⟨.reflChiral, by rw [r2_ext_iff]; simp [a, b, min_eq_right hle, max_eq_left hle]⟩

theorem projFundamentalDomain_mem_fundamentalDomain {p : R2} (hp : p ∈ ClassicalSquare) :
    projFundamentalDomain p ∈ FundamentalDomain := by
  obtain ⟨g, hg⟩ := exists_kleinFour_smul_eq_projFundamentalDomain p
  refine mem_fundamentalDomain_iff.mpr ⟨hg ▸ kleinFour_smul_mem_classicalSquare g hp, ?_⟩
  rw [projFundamentalDomain_def, vec2_zero, vec2_one]
  set a := min (p 0) (p 1); set b := max (p 0) (p 1)
  have hle : a ≤ b := min_le_max
  rcases le_total (a + b) (Real.sqrt 2) with hsum | hsum
  · rw [min_eq_left (by linarith : a ≤ Real.sqrt 2 - b),
      min_eq_left (by linarith : b ≤ Real.sqrt 2 - a)]
    exact ⟨hle, hsum⟩
  · rw [min_eq_right (by linarith : Real.sqrt 2 - b ≤ a),
      min_eq_right (by linarith : Real.sqrt 2 - a ≤ b)]
    exact ⟨by linarith, by linarith⟩

theorem projFundamentalDomain_eq_self {p : R2} (hp : p ∈ FundamentalDomain) :
    projFundamentalDomain p = p := by
  rw [mem_fundamentalDomain_iff] at hp
  rw [projFundamentalDomain_def, min_eq_left hp.2.1, max_eq_right hp.2.1,
    min_eq_left (by linarith [hp.2.2]), min_eq_left (by linarith [hp.2.2]), vec2_eta]

theorem projFundamentalDomain_kleinFour_smul (g : KleinFour) (p : R2) :
    projFundamentalDomain (g • p) = projFundamentalDomain p := by
  have hchiral (q : R2) : projFundamentalDomain (chiralSwap q) = projFundamentalDomain q := by
    rw [projFundamentalDomain_def, projFundamentalDomain_def, chiralSwap_zero_coord,
      chiralSwap_one_coord, min_comm (q 1) (q 0), max_comm (q 1) (q 0)]
  have hrc (q : R2) : projFundamentalDomain (reflChiral q) = projFundamentalDomain q := by
    rw [projFundamentalDomain_def, projFundamentalDomain_def, reflChiral_zero_coord,
      reflChiral_one_coord]
    have hmin : min (Real.sqrt 2 - q 0) (Real.sqrt 2 - q 1) =
        Real.sqrt 2 - max (q 0) (q 1) := by
      rcases le_total (q 0) (q 1) with h | h
      · rw [min_eq_right (by linarith), max_eq_right h]
      · rw [min_eq_left (by linarith), max_eq_left h]
    have hmax : max (Real.sqrt 2 - q 0) (Real.sqrt 2 - q 1) =
        Real.sqrt 2 - min (q 0) (q 1) := by
      rcases le_total (q 0) (q 1) with h | h
      · rw [max_eq_left (by linarith), min_eq_left h]
      · rw [max_eq_right (by linarith), min_eq_right h]
    rw [hmin, hmax, sub_sub_cancel, sub_sub_cancel, min_comm (Real.sqrt 2 - max (q 0) (q 1)),
      min_comm (Real.sqrt 2 - min (q 0) (q 1))]
  cases g with
  | id => rw [kleinFour_id_smul]
  | chiral => rw [kleinFour_chiral_smul]; exact hchiral p
  | refl =>
    rw [kleinFour_refl_smul,
      show reflR p = reflChiral (chiralSwap p) by ext i; fin_cases i <;> simp]
    exact (hrc _).trans (hchiral p)
  | reflChiral => rw [kleinFour_reflChiral_smul]; exact hrc p

theorem sum_kleinFour {M : Type*} [AddCommMonoid M] (f : KleinFour → M) :
    (∑ g : KleinFour, f g) = f .id + f .chiral + f .refl + f .reflChiral := by
  change Finset.sum {KleinFour.id, KleinFour.chiral, KleinFour.refl, KleinFour.reflChiral} f = _
  simp [Finset.sum_insert, add_assoc]

theorem sum_kleinFour_measure_apply {μ : KleinFour → Measure R2} (s : Set R2) :
    (∑ g : KleinFour, μ g) s = ∑ g : KleinFour, μ g s := by
  rw [sum_kleinFour, sum_kleinFour]; simp only [add_apply]

private lemma integral_sum_kleinFour {μ : KleinFour → Measure R2} {f : R2 → ℝ}
    (hf : ∀ g : KleinFour, Integrable f (μ g)) :
    (∫ x : R2, f x ∂(∑ g : KleinFour, μ g)) = ∑ g : KleinFour, ∫ x : R2, f x ∂(μ g) := by
  rw [sum_kleinFour, sum_kleinFour,
    integral_add_measure (((hf .id).add_measure (hf .chiral)).add_measure (hf .refl))
      (hf .reflChiral),
    integral_add_measure ((hf .id).add_measure (hf .chiral)) (hf .refl),
    integral_add_measure (hf .id) (hf .chiral)]

/-- $\mathbf{V}_4$-orbit symmetrization $\frac{1}{4}\sum_{g \in \mathbf{V}_4} g_\sharp \sigma$
of a probability measure $\sigma$ on $\mathbb{R}^2$. -/
noncomputable def symmetrizeClassical (σ : ProbabilityMeasure R2) : ProbabilityMeasure R2 :=
  ⟨(4 : ℝ≥0∞)⁻¹ • ∑ g : KleinFour, (σ : Measure R2).map (fun p ↦ g • p), ⟨by
    simp only [smul_apply, smul_eq_mul, sum_kleinFour_measure_apply]
    have hu (g : KleinFour) : ((σ : Measure R2).map (fun p ↦ g • p)) Set.univ = 1 := by
      rw [Measure.map_apply (measurable_kleinFour_smul g) MeasurableSet.univ]; simp
    simp_rw [hu, Finset.sum_const, Finset.card_univ, card_kleinFour, nsmul_eq_mul]
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩⟩

theorem symmetrizeClassical_toMeasure (σ : ProbabilityMeasure R2) :
    (symmetrizeClassical σ : Measure R2) =
      (4 : ℝ≥0∞)⁻¹ • ∑ g : KleinFour, (σ : Measure R2).map (fun p ↦ g • p) := by
  unfold symmetrizeClassical; rfl

theorem integral_symmetrizeClassical (σ : ProbabilityMeasure R2) {f : R2 → ℝ}
    (hf : ∀ g : KleinFour, Integrable (fun p ↦ f (g • p)) (σ : Measure R2))
    (hfm : AEStronglyMeasurable f (symmetrizeClassical σ : Measure R2)) :
    (∫ η : R2, f η ∂(symmetrizeClassical σ : Measure R2)) =
      (4 : ℝ)⁻¹ * ∑ g : KleinFour, ∫ p : R2, f (g • p) ∂(σ : Measure R2) := by
  have hac (g : KleinFour) :
      ((σ : Measure R2).map (fun p ↦ g • p)) ≪ (symmetrizeClassical σ : Measure R2) := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [symmetrizeClassical_toMeasure, smul_apply, smul_eq_mul, sum_kleinFour_measure_apply] at hs
    rcases mul_eq_zero.mp hs with h4 | hsum
    · exact absurd h4 (ENNReal.inv_ne_zero.mpr (by norm_num))
    · exact le_antisymm
        ((Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ g)).trans_eq hsum) bot_le
  have hint_g (g : KleinFour) : Integrable f ((σ : Measure R2).map (fun p ↦ g • p)) :=
    (integrable_map_measure (hfm.mono_ac (hac g))
      (measurable_kleinFour_smul g).aemeasurable).mpr (hf g)
  rw [symmetrizeClassical_toMeasure, integral_smul_measure, integral_sum_kleinFour hint_g]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact integral_map (measurable_kleinFour_smul g).aemeasurable (hint_g g).aestronglyMeasurable

/-- The $\mathbf{V}_4$-symmetrization of any probability measure supported in the fundamental
domain $\mathbf{F}$ is a classical measure in $\mathcal{P}(\mathcal{D})^G$. -/
theorem isClassicalMeasure_symmetrizeClassical {σ : ProbabilityMeasure R2}
    (hσ : (σ : Measure R2) FundamentalDomainᶜ = 0) :
    IsClassicalMeasure (symmetrizeClassical σ) := by
  rw [isClassicalMeasure_iff]
  have hsupp : (symmetrizeClassical σ : Measure R2) ClassicalSquareᶜ = 0 := by
    rw [symmetrizeClassical_toMeasure, smul_apply, smul_eq_mul, sum_kleinFour_measure_apply]
    have hzero (g : KleinFour) : ((σ : Measure R2).map (fun p ↦ g • p)) ClassicalSquareᶜ = 0 := by
      rw [Measure.map_apply (measurable_kleinFour_smul g) measurableSet_classicalSquare.compl]
      exact measure_mono_null (t := FundamentalDomainᶜ)
        (fun p hp hmem ↦ hp (kleinFour_smul_mem_classicalSquare g
          (fundamentalDomain_subset_classicalSquare hmem))) hσ
    simp_rw [hzero]; simp
  have hmap (h : KleinFour) :
      (symmetrizeClassical σ : Measure R2).map (fun p ↦ h • p) =
        (symmetrizeClassical σ : Measure R2) := by
    ext s hs
    rw [Measure.map_apply (measurable_kleinFour_smul h) hs]
    simp only [symmetrizeClassical_toMeasure, smul_apply, smul_eq_mul, sum_kleinFour_measure_apply]
    congr 1
    have hterm (g : KleinFour) :
        ((σ : Measure R2).map (fun p ↦ g • p)) ((fun p ↦ h • p) ⁻¹' s) =
          ((σ : Measure R2).map (fun p ↦ (h * g) • p)) s := by
      rw [Measure.map_apply (measurable_kleinFour_smul g)
          (hs.preimage (measurable_kleinFour_smul h)),
        Measure.map_apply (measurable_kleinFour_smul (h * g)) hs]
      congr 1; ext p; simp [mul_smul]
    simp_rw [hterm]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ ↦ rfl
  exact ⟨hsupp, by simpa [kleinFour_refl_smul] using hmap .refl,
    by simpa [kleinFour_chiral_smul] using hmap .chiral⟩

/-- Every classical measure $\nu \in \mathcal{P}(\mathcal{D})^G$ equals the $\mathbf{V}_4$-orbit
average of its pushforward `ν.map projFundamentalDomain`. -/
theorem symmetrizeClassical_map_projFundamentalDomain {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) :
    symmetrizeClassical (ν.map projFundamentalDomain) = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  rw [symmetrizeClassical_toMeasure, smul_apply, smul_eq_mul, sum_kleinFour_measure_apply]
  have hmap_g (g : KleinFour) :
      (((ν.map projFundamentalDomain : ProbabilityMeasure R2) : Measure R2).map
        (fun p ↦ g • p)) s =
        ∫⁻ p : R2, ((fun q : R2 ↦ g • projFundamentalDomain q) ⁻¹' s).indicator 1 p
          ∂(ν : Measure R2) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_kleinFour_smul g) hs,
      Measure.map_apply measurable_projFundamentalDomain
        (hs.preimage (measurable_kleinFour_smul g)),
      ← lintegral_indicator_one ((hs.preimage (measurable_kleinFour_smul g)).preimage
        measurable_projFundamentalDomain)]
    rfl
  simp_rw [hmap_g]
  have hm_g (g : KleinFour) :
      Measurable (((fun q : R2 ↦ g • projFundamentalDomain q) ⁻¹' s).indicator
        (1 : R2 → ℝ≥0∞)) :=
    measurable_const.indicator
      ((hs.preimage (measurable_kleinFour_smul g)).preimage measurable_projFundamentalDomain)
  have hl_sum :
      (∑ g : KleinFour, ∫⁻ p : R2,
          ((fun q : R2 ↦ g • projFundamentalDomain q) ⁻¹' s).indicator 1 p ∂(ν : Measure R2)) =
        ∫⁻ p : R2, ∑ g : KleinFour,
          ((fun q : R2 ↦ g • projFundamentalDomain q) ⁻¹' s).indicator 1 p ∂(ν : Measure R2) :=
    (lintegral_finsetSum Finset.univ fun g _ ↦ hm_g g).symm
  have hpt :
      (fun p : R2 ↦ ∑ g : KleinFour,
          ((fun q : R2 ↦ g • projFundamentalDomain q) ⁻¹' s).indicator (1 : R2 → ℝ≥0∞) p) =
        fun p : R2 ↦ ∑ g : KleinFour, ((fun q : R2 ↦ g • q) ⁻¹' s).indicator (1 : R2 → ℝ≥0∞) p := by
    ext p
    obtain ⟨h, hh⟩ := exists_kleinFour_smul_eq_projFundamentalDomain p
    have hterm (g : KleinFour) :
        ((fun q : R2 ↦ g • projFundamentalDomain q) ⁻¹' s).indicator (1 : R2 → ℝ≥0∞) p =
          ((fun q : R2 ↦ (g * h) • q) ⁻¹' s).indicator (1 : R2 → ℝ≥0∞) p := by
      by_cases hp_mem : g • projFundamentalDomain p ∈ s
      · have h1 : p ∈ (fun q : R2 ↦ g • projFundamentalDomain q) ⁻¹' s := hp_mem
        have h2 : p ∈ (fun q : R2 ↦ (g * h) • q) ⁻¹' s := by
          change (g * h) • p ∈ s; rw [mul_smul, hh]; exact hp_mem
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : p ∉ (fun q : R2 ↦ g • projFundamentalDomain q) ⁻¹' s := hp_mem
        have h2 : p ∉ (fun q : R2 ↦ (g * h) • q) ⁻¹' s := by
          change (g * h) • p ∉ s; rw [mul_smul, hh]; exact hp_mem
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    simp_rw [hterm]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun _ ↦ rfl
  have hm_g' (g : KleinFour) :
      Measurable (((fun q : R2 ↦ g • q) ⁻¹' s).indicator (1 : R2 → ℝ≥0∞)) :=
    measurable_const.indicator (hs.preimage (measurable_kleinFour_smul g))
  have hl_sum' :
      (∫⁻ p : R2, ∑ g : KleinFour, ((fun q : R2 ↦ g • q) ⁻¹' s).indicator (1 : R2 → ℝ≥0∞) p
          ∂(ν : Measure R2)) =
        ∑ g : KleinFour, ∫⁻ p : R2, ((fun q : R2 ↦ g • q) ⁻¹' s).indicator 1 p
          ∂(ν : Measure R2) :=
    lintegral_finsetSum Finset.univ fun g _ ↦ hm_g' g
  have hinv_g (g : KleinFour) :
      (∫⁻ p : R2, ((fun q : R2 ↦ g • q) ⁻¹' s).indicator (1 : R2 → ℝ≥0∞) p ∂(ν : Measure R2)) =
        (ν : Measure R2) s := by
    rw [lintegral_indicator_one (hs.preimage (measurable_kleinFour_smul g)),
      ← Measure.map_apply (measurable_kleinFour_smul g) hs, hν.map_kleinFour g]
  rw [hl_sum, hpt, hl_sum']
  simp_rw [hinv_g, Finset.sum_const, Finset.card_univ, card_kleinFour, nsmul_eq_mul]
  rw [← mul_assoc, show (4 : ℕ) = (4 : ℝ≥0∞) by rfl,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Pushing forward a symmetrized measure by `projFundamentalDomain` recovers the underlying
fundamental-domain measure $\sigma$. -/
theorem map_projFundamentalDomain_symmetrizeClassical {σ : ProbabilityMeasure R2}
    (hσ : (σ : Measure R2) FundamentalDomainᶜ = 0) :
    (symmetrizeClassical σ).map projFundamentalDomain = σ := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_projFundamentalDomain hs,
    symmetrizeClassical_toMeasure, smul_apply, smul_eq_mul, sum_kleinFour_measure_apply]
  have hterm (g : KleinFour) :
      ((σ : Measure R2).map (fun p ↦ g • p)) (projFundamentalDomain ⁻¹' s) =
        (σ : Measure R2) s := by
    rw [Measure.map_apply (measurable_kleinFour_smul g)
      (hs.preimage measurable_projFundamentalDomain)]
    have hpre : (fun p : R2 ↦ g • p) ⁻¹' (projFundamentalDomain ⁻¹' s) =
        projFundamentalDomain ⁻¹' s := by
      ext p; simp [projFundamentalDomain_kleinFour_smul]
    rw [hpre]
    refine measure_congr (Filter.Eventually.mono (mem_ae_iff.mpr hσ) fun p hpF ↦ ?_)
    rw [Set.mem_preimage, projFundamentalDomain_eq_self hpF]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_kleinFour, nsmul_eq_mul]
  rw [← mul_assoc, show (4 : ℕ) = (4 : ℝ≥0∞) by rfl,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Existence and uniqueness of the fundamental-domain representation $\nu = \frac{1}{4}\sum_{g \in
\mathbf{V}_4} g_\sharp \sigma$ for every classical measure $\nu \in \mathcal{P}(\mathcal{D})^G$. -/
theorem exists_unique_symmetrizeClassical_of_isClassicalMeasure {ν : ProbabilityMeasure R2}
    (hν : IsClassicalMeasure ν) :
    ∃! σ : ProbabilityMeasure R2,
      (σ : Measure R2) FundamentalDomainᶜ = 0 ∧ symmetrizeClassical σ = ν := by
  refine ⟨ν.map projFundamentalDomain, ⟨?_, symmetrizeClassical_map_projFundamentalDomain hν⟩, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply measurable_projFundamentalDomain
        isClosed_fundamentalDomain.measurableSet.compl]
    exact measure_mono_null (t := ClassicalSquareᶜ)
      (fun p hp hsq ↦ hp (projFundamentalDomain_mem_fundamentalDomain hsq))
      (isClassicalMeasure_iff.mp hν).1
  · rintro σ ⟨hσ, rfl⟩; exact (map_projFundamentalDomain_symmetrizeClassical hσ).symm

/-- Canonical bijection $\mathcal{P}(\mathcal{D})^G \simeq \mathcal{P}(\mathbf{F})$ between
classical measures and probability measures supported on the fundamental domain $\mathbf{F}$. -/
noncomputable def classicalMeasureEquivFundamentalDomain :
    {ν : ProbabilityMeasure R2 // IsClassicalMeasure ν} ≃
      {σ : ProbabilityMeasure R2 // (σ : Measure R2) FundamentalDomainᶜ = 0} where
  toFun ν := ⟨ν.1.map projFundamentalDomain, by
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply measurable_projFundamentalDomain
        isClosed_fundamentalDomain.measurableSet.compl]
    exact measure_mono_null (t := ClassicalSquareᶜ)
      (fun p hp hsq ↦ hp (projFundamentalDomain_mem_fundamentalDomain hsq))
      (isClassicalMeasure_iff.mp ν.2).1⟩
  invFun σ := ⟨symmetrizeClassical σ.1, isClassicalMeasure_symmetrizeClassical σ.2⟩
  left_inv ν := Subtype.ext (symmetrizeClassical_map_projFundamentalDomain ν.2)
  right_inv σ := Subtype.ext (map_projFundamentalDomain_symmetrizeClassical σ.2)

/-- $\mathbf{V}_4$-orbit symmetrization of a point mass $\delta_p$. -/
noncomputable def symmetrizeDirac (p : R2) : ProbabilityMeasure R2 :=
  symmetrizeClassical (diracProba p)

theorem symmetrizeDirac_def (p : R2) : symmetrizeDirac p = symmetrizeClassical (diracProba p) := by
  rfl

theorem isClassicalMeasure_symmetrizeDirac {p : R2} (hp : p ∈ ClassicalSquare) :
    IsClassicalMeasure (symmetrizeDirac p) := by
  rw [symmetrizeDirac_def]
  have heq : symmetrizeClassical (diracProba p) =
      symmetrizeClassical (diracProba (projFundamentalDomain p)) := by
    obtain ⟨h, hh⟩ := exists_kleinFour_smul_eq_projFundamentalDomain p
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    simp only [symmetrizeClassical_toMeasure, smul_apply, smul_eq_mul, sum_kleinFour_measure_apply]
    congr 1
    have hdir (g : KleinFour) :
        ((diracProba p : Measure R2).map (fun q ↦ (g * h) • q)) s =
          ((diracProba (projFundamentalDomain p) : Measure R2).map (fun q ↦ g • q)) s := by
      rw [Measure.map_apply (measurable_kleinFour_smul (g * h)) hs,
        Measure.map_apply (measurable_kleinFour_smul g) hs,
        diracProba_toMeasure_apply' _ (hs.preimage (measurable_kleinFour_smul (g * h))),
        diracProba_toMeasure_apply' _ (hs.preimage (measurable_kleinFour_smul g))]
      by_cases hp_mem : g • projFundamentalDomain p ∈ s
      · rw [Set.indicator_of_mem (by simpa [Set.mem_preimage, mul_smul, hh] using hp_mem),
          Set.indicator_of_mem (by simpa [Set.mem_preimage] using hp_mem)]; rfl
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_preimage, mul_smul, hh] using hp_mem),
          Set.indicator_of_notMem (by simpa [Set.mem_preimage] using hp_mem)]
    exact (Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ (hdir g).symm).symm
  rw [heq]
  refine isClassicalMeasure_symmetrizeClassical ?_
  rw [diracProba_toMeasure_apply' _ isClosed_fundamentalDomain.measurableSet.compl]
  simp [projFundamentalDomain_mem_fundamentalDomain hp]

theorem integral_symmetrizeDirac (p : R2) (f : R2 → ℝ) (hfm : Measurable f) :
    (∫ η : R2, f η ∂(symmetrizeDirac p : Measure R2)) =
      (4 : ℝ)⁻¹ * ∑ g : KleinFour, f (g • p) := by
  rw [symmetrizeDirac_def, integral_symmetrizeClassical (diracProba p)
    (fun _ ↦ integrable_dirac (by simp)) hfm.aestronglyMeasurable]
  congr 1; refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [show (diracProba p : Measure R2) = Measure.dirac p from by
    ext s hs; rw [diracProba_toMeasure_apply' p hs, Measure.dirac_apply' p hs]]
  exact integral_dirac' (fun q ↦ f (g • q)) p
    (hfm.comp (measurable_kleinFour_smul g)).stronglyMeasurable

end Papers.arxiv_2603_28853
