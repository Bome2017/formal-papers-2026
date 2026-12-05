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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2603_28853.Defs
public import Papers.arxiv_2603_28853.MomentBounds
public import Papers.arxiv_2603_28853.SelfDualMoments

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Dynamical Free Energy Densities, Rate Functions, and Regularizations I and III

This module formalizes the Arzelà–Ascoli compactness theorem on $C(X, \mathbb{R})$, goodness of
Regularizations I and III (the global dynamical free energy density on $\mathscr{C}$ and
$\mathbb{R}^2$ and the $\alpha$-local dynamical free energy density on $\mathbb{R}^2$), structural
properties of rate functions and $\alpha$-local rate functions, and universal two-sided bounds from
Sections 3.1.1 and 3.4 and Appendices D and E of Poland and Rogelberg, `arXiv:2603.28853v1`, under
standard Lean axioms.

## Main declarations

- `isCompact_closure_range_of_locallyBounded_uniformlyEquicontinuous`,
  `arzelaAscoli_of_locallyBounded_uniformlyEquicontinuous`: Arzelà–Ascoli relative compactness and
  locally uniform convergent subsequence extraction in $C(X, \mathbb{R})$.
- `CrossingCorrelator.dynFreeEnergy_compactBound`,
  `CrossingCorrelator.dynFreeEnergy_uniformEquicontinuous`, `equicontinuous_dynFreeEnergyRegX`,
  `isCompact_closure_range_dynFreeEnergyRegX`, `isGoodRegularization_dynFreeEnergyRegX`,
  `isGoodRegularization_dynFreeEnergyReg`: goodness of Regularization I on $\mathbb{R}^2$ and
  $\mathscr{C}$ and symmetry/monotonicity/Lipschitz properties of rate functions.
- `rateBoundLowerBase`, `rateBoundLowerBase_eq_paper_form`,
  `CrossingCorrelator.dynFreeEnergy_ge_rateBoundLowerBase`, `universalRateUpper`,
  `universalRateLower`, `universal_rate_function_bound`: Jensen and identity lower bounds,
  universal bounds $\lambda_- \le \lambda \le \lambda_+$ on rate functions, and the $\Sigma = 0$
  diagonal collapse $\lambda(t, t) = \max(0, 2t)$.
- `CrossingCorrelator.hasFDerivAt_alphaLocalFreeEnergy`,
  `CrossingCorrelator.alphaLocal_uniform_grad_bound`,
  `CrossingCorrelator.alphaLocalFreeEnergy_compactBound`,
  `CrossingCorrelator.alphaLocalFreeEnergy_uniformEquicontinuous`,
  `isGoodRegularization_alphaLocalFreeEnergyReg`, `universal_bound_on_local_rate_func`: goodness of
  Regularization III for arbitrary $\alpha \in \mathbb{R}$, accumulation-point properties, and the
  universal two-sided bound $(x_0 + x_1)/2 \le \lambda(\alpha; \boldsymbol{x}) \le \max(0, x_0) +
  \max(0, x_1)$ for $\alpha > 0$.

## Source correspondence

- `\label{aathm}`: `isCompact_closure_range_of_locallyBounded_uniformlyEquicontinuous`,
  `arzelaAscoli_of_locallyBounded_uniformlyEquicontinuous`.
- `\label{preaa}`, `\label{compactbound}`, `\label{uniformequi}`, `\label{prop:goodnesspreview}`:
  `CrossingCorrelator.dynFreeEnergy_compactBound`,
  `CrossingCorrelator.dynFreeEnergy_uniformEquicontinuous`, `equicontinuous_dynFreeEnergyRegX`,
  `isCompact_closure_range_dynFreeEnergyRegX`, `isGoodRegularization_dynFreeEnergyRegX`,
  `isGoodRegularization_dynFreeEnergyReg`.
- `\label{universalratefunctionbound}`, `\label{proofofuniversalratefuncbound}`:
  `rateBoundLowerBase`, `rateBoundLowerBase_eq_paper_form`,
  `CrossingCorrelator.dynFreeEnergy_ge_rateBoundLowerBase`, `universalRateUpper`,
  `universalRateLower`, `universal_rate_function_bound`.
- `\label{preaa2}`, `\label{localgradbound}`, `\label{universalboundonlocalratefunc}`:
  `CrossingCorrelator.hasFDerivAt_alphaLocalFreeEnergy`,
  `CrossingCorrelator.partial_zero_alphaLocalFreeEnergy`,
  `CrossingCorrelator.partial_one_alphaLocalFreeEnergy`,
  `CrossingCorrelator.alphaLocal_uniform_grad_bound`,
  `CrossingCorrelator.alphaLocalFreeEnergy_compactBound`,
  `CrossingCorrelator.alphaLocalFreeEnergy_uniformEquicontinuous`,
  `isGoodRegularization_alphaLocalFreeEnergyReg`, `universal_bound_on_local_rate_func`.
-/

public section

namespace Papers.arxiv_2603_28853

open Asymptotics Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Real InnerProductSpace ENNReal

/-! ### 1. Arzelà–Ascoli compactness and locally uniform convergence in `C(X, ℝ)` -/

/-- A locally uniformly bounded and uniformly equicontinuous sequence in $C(X, \mathbb{R})$ on a
pseudometric space $X$ has compact closure in the compact-open topology. -/
theorem isCompact_closure_range_of_locallyBounded_uniformlyEquicontinuous
    {X : Type*} [PseudoMetricSpace X] (f : ℕ → C(X, ℝ))
    (hbdd : ∀ A : Set X, IsCompact A → ∃ M : ℝ, ∀ n, ∀ x ∈ A, |f n x| ≤ M)
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ n x y, dist x y < δ → |f n x - f n y| < ε) :
    IsCompact (closure (Set.range f)) := by
  have hue : UniformEquicontinuous (fun n (x : X) ↦ (f n x : ℝ)) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := hequi ε hε
    exact ⟨δ, hδ, fun x y hxy n ↦ by simpa only [Real.dist_eq] using hδ_bound n x y hxy⟩
  have hpt : ∀ x : X, ∃ Q : Set ℝ, IsCompact Q ∧ ∀ n : ℕ, f n x ∈ Q := by
    intro x
    obtain ⟨M, hM⟩ := hbdd {x} isCompact_singleton
    refine ⟨Set.Icc (-M) M, isCompact_Icc, fun n ↦ ?_⟩
    exact abs_le.mp (hM n x (Set.mem_singleton x))
  exact ArzelaAscoli.isCompact_closure_range_of_equicontinuous hue.equicontinuous hpt

/-- **Arzelà–Ascoli theorem on `C(X, ℝ)`**: every locally uniformly bounded and uniformly
equicontinuous sequence $\{f_n\}_{n \in \mathbb{N}} \subset C(X, \mathbb{R})$ on a locally compact,
hemicompact metric space $X$ has compact closure and admits a subsequence converging in the
compact-open topology, locally uniformly, and uniformly on every compact subset of $X$. -/
theorem arzelaAscoli_of_locallyBounded_uniformlyEquicontinuous
    {X : Type*} [MetricSpace X] [WeaklyLocallyCompactSpace X] [HemicompactSpace X]
    (f : ℕ → C(X, ℝ))
    (hbdd : ∀ A : Set X, IsCompact A → ∃ M : ℝ, ∀ n, ∀ x ∈ A, |f n x| ≤ M)
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ n x y, dist x y < δ → |f n x - f n y| < ε) :
    IsCompact (closure (Set.range f)) ∧
      ∃ (g : C(X, ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
        Filter.Tendsto (fun k ↦ f (φ k)) Filter.atTop (𝓝 g) ∧
        TendstoLocallyUniformly (fun k x ↦ f (φ k) x) g Filter.atTop ∧
        ∀ A : Set X, IsCompact A →
          TendstoUniformlyOn (fun k x ↦ f (φ k) x) g Filter.atTop A := by
  have hcpt := isCompact_closure_range_of_locallyBounded_uniformlyEquicontinuous f hbdd hequi
  have hmet : MetrizableSpace C(X, ℝ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  have hseq : IsSeqCompact (closure (Set.range f)) := hcpt.isSeqCompact
  obtain ⟨g, -, φ, hφ, htend⟩ := hseq (fun n ↦ subset_closure (Set.mem_range_self n))
  refine ⟨hcpt, g, φ, hφ, htend, ?_, ?_⟩
  · exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp htend
  · exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp htend

/-! ### 2. Global dynamical free energy densities and Regularization I -/

namespace CrossingCorrelator

section GlobalBounds

variable {Δ : ℝ} (G : CrossingCorrelator Δ)

/-- Pointwise $L^1$ norm bound $|\lambda(\boldsymbol{x})| \le |x_0| + |x_1|$ for every crossing
correlator. -/
theorem abs_dynFreeEnergy_le_l1 (x : R2) : |G.dynFreeEnergy x| ≤ |x 0| + |x 1| := by
  simpa only [G.dynFreeEnergy_zero, sub_zero, PiLp.zero_apply] using
    G.abs_dynFreeEnergy_sub_le_l1 x 0

/-- **Compact boundedness of dynamical free energy densities**: on every compact subset
$A \subset \mathbb{R}^2$, $|\lambda(\boldsymbol{x})| \le M_A$ uniformly in $\Delta > 0$,
`G : CrossingCorrelator Δ`, and $\boldsymbol{x} \in A$, with
$M_A = \sup_{\boldsymbol{y} \in A} (|y_0| + |y_1|)$. -/
theorem dynFreeEnergy_compactBound {A : Set R2} (hA : IsCompact A) {x : R2} (hx : x ∈ A) :
    |G.dynFreeEnergy x| ≤ sSup ((fun y : R2 ↦ |y 0| + |y 1|) '' A) := by
  have hcont : Continuous (fun y : R2 ↦ |y 0| + |y 1|) :=
    (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)).add
      (continuous_abs.comp (PiLp.continuous_apply 2 _ 1))
  have hbdd : BddAbove ((fun y : R2 ↦ |y 0| + |y 1|) '' A) := (hA.image hcont).bddAbove
  exact (G.abs_dynFreeEnergy_le_l1 x).trans (le_csSup hbdd ⟨x, hx, rfl⟩)

/-- **Uniform equicontinuity of dynamical free energy densities**: for every $\varepsilon > 0$,
$\delta = \varepsilon / \sqrt{2} > 0$ satisfies $|\lambda(\boldsymbol{x}) -
\lambda(\boldsymbol{y})| < \varepsilon$ whenever $\|\boldsymbol{x} - \boldsymbol{y}\| < \delta$,
uniformly over all $\Delta > 0$ and `G : CrossingCorrelator Δ`. -/
theorem dynFreeEnergy_uniformEquicontinuous {ε : ℝ} (hε : 0 < ε) :
    0 < ε / Real.sqrt 2 ∧
      ∀ (Δ : ℝ), 0 < Δ → ∀ (G : CrossingCorrelator Δ) (x y : R2),
        ‖x - y‖ < ε / Real.sqrt 2 → |G.dynFreeEnergy x - G.dynFreeEnergy y| < ε := by
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  refine ⟨div_pos hε h2pos, fun Δ _ G x y hxy ↦ ?_⟩
  calc |G.dynFreeEnergy x - G.dynFreeEnergy y|
      ≤ Real.sqrt 2 * ‖x - y‖ := G.abs_dynFreeEnergy_sub_le_norm x y
    _ < Real.sqrt 2 * (ε / Real.sqrt 2) := mul_lt_mul_of_pos_left hxy h2pos
    _ = ε := mul_div_cancel₀ ε h2pos.ne'

end GlobalBounds

end CrossingCorrelator

/-- Uniform equicontinuity of any sequence of dynamical free energy densities in
$C(\mathbb{R}^2, \mathbb{R})$. -/
theorem uniformEquicontinuous_dynFreeEnergyRegX (Δ : ℕ → ℝ) (G : ∀ n, CrossingCorrelator (Δ n)) :
    UniformEquicontinuous (fun n (x : R2) ↦ ((dynFreeEnergyRegX Δ).regulatedSeq G n) x) := by
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨hδ_pos, hδ⟩ := CrossingCorrelator.dynFreeEnergy_uniformEquicontinuous hε
  refine ⟨ε / Real.sqrt 2, hδ_pos, fun x y hxy n ↦ ?_⟩
  rw [Real.dist_eq, Regularization.regulatedSeq_apply, dynFreeEnergyRegX_map,
    ContinuousMap.coe_mk]
  rw [dist_eq_norm] at hxy
  exact hδ (Δ n) (G n).dim_pos (G n) x y hxy

/-- Equicontinuity of any sequence of dynamical free energy densities in
$C(\mathbb{R}^2, \mathbb{R})$. -/
theorem equicontinuous_dynFreeEnergyRegX (Δ : ℕ → ℝ) (G : ∀ n, CrossingCorrelator (Δ n)) :
    Equicontinuous (fun n ↦ ⇑((dynFreeEnergyRegX Δ).regulatedSeq G n)) :=
  (uniformEquicontinuous_dynFreeEnergyRegX Δ G).equicontinuous

/-- Relative compactness in $C(\mathbb{R}^2, \mathbb{R})$ of any sequence of dynamical free energy
densities. -/
theorem isCompact_closure_range_dynFreeEnergyRegX (Δ : ℕ → ℝ)
    (G : ∀ n, CrossingCorrelator (Δ n)) :
    IsCompact (closure (Set.range ((dynFreeEnergyRegX Δ).regulatedSeq G))) := by
  refine isCompact_closure_range_of_locallyBounded_uniformlyEquicontinuous _ ?_ ?_
  · intro A hA
    rcases A.eq_empty_or_nonempty with rfl | ⟨_, _⟩
    · exact ⟨0, fun _ _ hx ↦ False.elim (Set.notMem_empty _ hx)⟩
    · refine ⟨sSup ((fun y : R2 ↦ |y 0| + |y 1|) '' A), fun n x hx ↦ ?_⟩
      rw [Regularization.regulatedSeq_apply, dynFreeEnergyRegX_map, ContinuousMap.coe_mk]
      exact (G n).dynFreeEnergy_compactBound hA hx
  · intro ε hε
    obtain ⟨hδ_pos, hδ⟩ := CrossingCorrelator.dynFreeEnergy_uniformEquicontinuous hε
    refine ⟨ε / Real.sqrt 2, hδ_pos, fun n x y hxy ↦ ?_⟩
    simp only [Regularization.regulatedSeq_apply, dynFreeEnergyRegX_map, ContinuousMap.coe_mk]
    exact hδ (Δ n) (G n).dim_pos (G n) x y (dist_eq_norm x y ▸ hxy)

/-- **Goodness of Regularization I in $\boldsymbol{x}$-coordinates**: `dynFreeEnergyRegX Δ` is a
good regularization into $C(\mathbb{R}^2, \mathbb{R})$ for every dimension sequence $\Delta$. -/
theorem isGoodRegularization_dynFreeEnergyRegX (Δ : ℕ → ℝ) :
    IsGoodRegularization Δ C(R2, ℝ) (dynFreeEnergyRegX Δ) := by
  rw [isGoodRegularization_iff]
  refine ⟨ContinuousMap.metrizableSpace_of_hemicompactSpace, ?_⟩
  intro _ _ G
  exact isCompact_closure_range_dynFreeEnergyRegX Δ G

/-- Subsequential locally uniform convergence for the dynamical free energy density of any heavying
sequence. -/
theorem exists_subseq_tendsto_dynFreeEnergyRegX (H : HeavyingSequence) :
    ∃ (f : C(R2, ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (fun k ↦ (dynFreeEnergyRegX H.dim).regulatedSeq H.corr (φ k))
        Filter.atTop (𝓝 f) ∧
      TendstoLocallyUniformly (fun k x ↦ (H.corr (φ k)).dynFreeEnergy x) f Filter.atTop ∧
      ∀ A : Set R2, IsCompact A →
        TendstoUniformlyOn (fun k x ↦ (H.corr (φ k)).dynFreeEnergy x) f Filter.atTop A := by
  obtain ⟨_, f, φ, hφ, htend, hloc, huni⟩ := arzelaAscoli_of_locallyBounded_uniformlyEquicontinuous
    ((dynFreeEnergyRegX H.dim).regulatedSeq H.corr)
    (fun A hA ↦ by
      rcases A.eq_empty_or_nonempty with rfl | ⟨_, _⟩
      · exact ⟨0, fun _ _ hx ↦ False.elim (Set.notMem_empty _ hx)⟩
      · refine ⟨sSup ((fun y : R2 ↦ |y 0| + |y 1|) '' A), fun n x hx ↦ ?_⟩
        rw [Regularization.regulatedSeq_apply, dynFreeEnergyRegX_map, ContinuousMap.coe_mk]
        exact (H.corr n).dynFreeEnergy_compactBound hA hx)
    (fun ε hε ↦ by
      obtain ⟨hδ_pos, hδ⟩ := CrossingCorrelator.dynFreeEnergy_uniformEquicontinuous hε
      refine ⟨ε / Real.sqrt 2, hδ_pos, fun n x y hxy ↦ ?_⟩
      simp only [Regularization.regulatedSeq_apply, dynFreeEnergyRegX_map, ContinuousMap.coe_mk]
      exact hδ (H.dim n) (H.dim_pos n) (H.corr n) x y (dist_eq_norm x y ▸ hxy))
  simp only [Regularization.regulatedSeq_apply, dynFreeEnergyRegX_map, ContinuousMap.coe_mk]
    at hloc huni
  exact ⟨f, φ, hφ, htend, hloc, huni⟩

/-- Homeomorphism $C(\mathscr{C}, \mathbb{R}) \simeq_t C(\mathbb{R}^2, \mathbb{R})$ induced by
`causalDiamondHomeomorph`. -/
noncomputable def continuousMapCausalDiamondHomeomorph :
    C(CausalDiamond, ℝ) ≃ₜ C(R2, ℝ) :=
  (UniformEquiv.arrowCongr causalDiamondHomeomorph (UniformEquiv.refl ℝ)).toHomeomorph

@[simp] theorem continuousMapCausalDiamondHomeomorph_apply (f : C(CausalDiamond, ℝ)) (x : R2) :
    continuousMapCausalDiamondHomeomorph f x = f (causalDiamondHomeomorph.symm x) := by rfl

@[simp] theorem continuousMapCausalDiamondHomeomorph_symm_apply (g : C(R2, ℝ))
    (p : CausalDiamond) :
    continuousMapCausalDiamondHomeomorph.symm g p = g (causalDiamondHomeomorph p) := by rfl

/-- **Goodness of Regularization I on the causal diamond $\mathscr{C}$**: `dynFreeEnergyReg Δ` is a
good regularization into $C(\mathscr{C}, \mathbb{R})$ for every dimension sequence $\Delta$. -/
theorem isGoodRegularization_dynFreeEnergyReg (Δ : ℕ → ℝ) :
    IsGoodRegularization Δ C(CausalDiamond, ℝ) (dynFreeEnergyReg Δ) := by
  rw [isGoodRegularization_iff]
  refine ⟨ContinuousMap.metrizableSpace_of_hemicompactSpace, ?_⟩
  intro _ _ G
  have hrange : Set.range ((dynFreeEnergyReg Δ).regulatedSeq G) =
      continuousMapCausalDiamondHomeomorph.symm ''
        Set.range ((dynFreeEnergyRegX Δ).regulatedSeq G) := by
    ext g
    simp only [Set.mem_range, Set.mem_image, Regularization.regulatedSeq_apply,
      dynFreeEnergyReg_map, dynFreeEnergyRegX_map]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨⟨(G n).dynFreeEnergy, (G n).continuous_dynFreeEnergy⟩, ⟨n, rfl⟩, ?_⟩
      ext p
      simp [CrossingCorrelator.dynFreeEnergyDiamond_eq_comp]
    · rintro ⟨f, ⟨n, rfl⟩, rfl⟩
      refine ⟨n, ?_⟩
      ext p
      simp [CrossingCorrelator.dynFreeEnergyDiamond_eq_comp]
  rw [hrange, ← continuousMapCausalDiamondHomeomorph.symm.image_closure]
  exact (isCompact_closure_range_dynFreeEnergyRegX Δ G).image
    continuousMapCausalDiamondHomeomorph.symm.continuous

/-- Every heavying sequence admits a maximally heavy rate function in $C(\mathscr{C}, \mathbb{R})$
under Regularization I. -/
theorem exists_rateFunction_dynFreeEnergyReg (H : HeavyingSequence) :
    ∃ f : C(CausalDiamond, ℝ), IsMaximallyHeavyObservable H (dynFreeEnergyReg H.dim) f :=
  (isGoodRegularization_dynFreeEnergyReg H.dim).exists_isMaximallyHeavyObservable H

/-- Every heavying sequence admits a maximally heavy rate function in $C(\mathbb{R}^2, \mathbb{R})$
under Regularization I. -/
theorem exists_rateFunction_dynFreeEnergyRegX (H : HeavyingSequence) :
    ∃ f : C(R2, ℝ), IsMaximallyHeavyObservable H (dynFreeEnergyRegX H.dim) f :=
  (isGoodRegularization_dynFreeEnergyRegX H.dim).exists_isMaximallyHeavyObservable H

private lemma tendsto_eval_of_tendsto_dynFreeEnergyRegX {H : HeavyingSequence} {φ : ℕ → ℕ}
    {f : C(R2, ℝ)}
    (htend : Filter.Tendsto ((dynFreeEnergyRegX H.dim).regulatedSeq H.corr ∘ φ)
      Filter.atTop (𝓝 f)) (z : R2) :
    Filter.Tendsto (fun k ↦ (H.corr (φ k)).dynFreeEnergy z) Filter.atTop (𝓝 (f z)) := by
  simpa only [Function.comp_apply, Regularization.regulatedSeq_apply, dynFreeEnergyRegX_map,
    ContinuousMap.coe_mk] using htend.eval_const z

section RateFunctionProperties

variable {H : HeavyingSequence} {f : C(R2, ℝ)}

/-- Any rate function $f$ accumulated under Regularization I satisfies the self-dual normalization
$f(\boldsymbol{0}) = 0$. -/
theorem rateFunction_apply_zero
    (hf : IsMaximallyHeavyObservable H (dynFreeEnergyRegX H.dim) f) : f 0 = 0 := by
  have hmet : MetrizableSpace C(R2, ℝ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  obtain ⟨φ, -, htend⟩ := (isMaximallyHeavyObservable_iff_subseq H _ f).mp hf
  have heval := tendsto_eval_of_tendsto_dynFreeEnergyRegX htend 0
  have hconst : (fun k ↦ (H.corr (φ k)).dynFreeEnergy 0) = fun _ ↦ (0 : ℝ) := by
    ext k; exact (H.corr (φ k)).dynFreeEnergy_zero
  rw [hconst] at heval
  exact tendsto_nhds_unique heval tendsto_const_nhds

/-- Any rate function $f$ accumulated under Regularization I satisfies $s$-$t$ crossing symmetry
$f(\boldsymbol{x}) = (x_0 + x_1) + f(-\boldsymbol{x})$. -/
theorem rateFunction_crossing
    (hf : IsMaximallyHeavyObservable H (dynFreeEnergyRegX H.dim) f) (x : R2) :
    f x = (x 0 + x 1) + f (-x) := by
  have hmet : MetrizableSpace C(R2, ℝ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  obtain ⟨φ, -, htend⟩ := (isMaximallyHeavyObservable_iff_subseq H _ f).mp hf
  have hev1 := tendsto_eval_of_tendsto_dynFreeEnergyRegX htend x
  have hev2 := tendsto_eval_of_tendsto_dynFreeEnergyRegX htend (-x)
  have heq : (fun k ↦ (H.corr (φ k)).dynFreeEnergy x) =
      fun k ↦ (x 0 + x 1) + (H.corr (φ k)).dynFreeEnergy (-x) := by
    ext k; exact (H.corr (φ k)).dynFreeEnergy_crossing x
  rw [heq] at hev1
  exact tendsto_nhds_unique hev1 (hev2.const_add (x 0 + x 1))

/-- Any rate function $f$ accumulated under Regularization I is chirally symmetric:
$f(\bar{x}, x) = f(x, \bar{x})$. -/
theorem rateFunction_chiral
    (hf : IsMaximallyHeavyObservable H (dynFreeEnergyRegX H.dim) f) (x : R2) :
    f (chiralSwap x) = f x := by
  have hmet : MetrizableSpace C(R2, ℝ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  obtain ⟨φ, -, htend⟩ := (isMaximallyHeavyObservable_iff_subseq H _ f).mp hf
  have hev1 := tendsto_eval_of_tendsto_dynFreeEnergyRegX htend (chiralSwap x)
  have hev2 := tendsto_eval_of_tendsto_dynFreeEnergyRegX htend x
  have heq : (fun k ↦ (H.corr (φ k)).dynFreeEnergy (chiralSwap x)) =
      fun k ↦ (H.corr (φ k)).dynFreeEnergy x := by
    ext k; exact (H.corr (φ k)).dynFreeEnergy_chiral x
  rw [heq] at hev1
  exact tendsto_nhds_unique hev1 hev2

/-- Any rate function $f$ accumulated under Regularization I is coordinatewise monotone. -/
theorem rateFunction_mono_coord
    (hf : IsMaximallyHeavyObservable H (dynFreeEnergyRegX H.dim) f)
    {x y : R2} (hx₀ : x 0 ≤ y 0) (hx₁ : x 1 ≤ y 1) : f x ≤ f y := by
  have hmet : MetrizableSpace C(R2, ℝ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  obtain ⟨φ, -, htend⟩ := (isMaximallyHeavyObservable_iff_subseq H _ f).mp hf
  exact le_of_tendsto_of_tendsto (tendsto_eval_of_tendsto_dynFreeEnergyRegX htend x)
    (tendsto_eval_of_tendsto_dynFreeEnergyRegX htend y)
    (Filter.Eventually.of_forall fun k ↦ (H.corr (φ k)).dynFreeEnergy_mono_coord hx₀ hx₁)

/-- Any rate function $f$ accumulated under Regularization I is $1$-Lipschitz in the $L^1$ norm:
$|f(\boldsymbol{x}) - f(\boldsymbol{y})| \le |x_0 - y_0| + |x_1 - y_1|$. -/
theorem abs_rateFunction_sub_le_l1
    (hf : IsMaximallyHeavyObservable H (dynFreeEnergyRegX H.dim) f) (x y : R2) :
    |f x - f y| ≤ |x 0 - y 0| + |x 1 - y 1| := by
  have hmet : MetrizableSpace C(R2, ℝ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  obtain ⟨φ, -, htend⟩ := (isMaximallyHeavyObservable_iff_subseq H _ f).mp hf
  have hev : Filter.Tendsto
      (fun k ↦ |(H.corr (φ k)).dynFreeEnergy x - (H.corr (φ k)).dynFreeEnergy y|)
      Filter.atTop (𝓝 |f x - f y|) :=
    ((tendsto_eval_of_tendsto_dynFreeEnergyRegX htend x).sub
      (tendsto_eval_of_tendsto_dynFreeEnergyRegX htend y)).abs
  exact le_of_tendsto hev (Filter.Eventually.of_forall fun k ↦
    (H.corr (φ k)).abs_dynFreeEnergy_sub_le_l1 x y)

/-- Any rate function $f$ accumulated under Regularization I is $\sqrt{2}$-Lipschitz in the
Euclidean norm: $|f(\boldsymbol{x}) - f(\boldsymbol{y})| \le \sqrt{2} \|\boldsymbol{x} -
\boldsymbol{y}\|$. -/
theorem abs_rateFunction_sub_le_norm
    (hf : IsMaximallyHeavyObservable H (dynFreeEnergyRegX H.dim) f) (x y : R2) :
    |f x - f y| ≤ Real.sqrt 2 * ‖x - y‖ := by
  have hmet : MetrizableSpace C(R2, ℝ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  obtain ⟨φ, -, htend⟩ := (isMaximallyHeavyObservable_iff_subseq H _ f).mp hf
  have hev : Filter.Tendsto
      (fun k ↦ |(H.corr (φ k)).dynFreeEnergy x - (H.corr (φ k)).dynFreeEnergy y|)
      Filter.atTop (𝓝 |f x - f y|) :=
    ((tendsto_eval_of_tendsto_dynFreeEnergyRegX htend x).sub
      (tendsto_eval_of_tendsto_dynFreeEnergyRegX htend y)).abs
  exact le_of_tendsto hev (Filter.Eventually.of_forall fun k ↦
    (H.corr (φ k)).abs_dynFreeEnergy_sub_le_norm x y)

end RateFunctionProperties

/-! ### 3. Universal bounds on rate functions -/

/-- One-dimensional base function $f(t) = \log(\rho(t) / \rho_*) / \sqrt{2}$ appearing in the
universal Jensen lower bound on rate functions. -/
noncomputable def rateBoundLowerBase (t : ℝ) : ℝ := Real.log (rhoOfX t / rhoStar) / Real.sqrt 2

theorem rateBoundLowerBase_def (t : ℝ) :
    rateBoundLowerBase t = Real.log (rhoOfX t / rhoStar) / Real.sqrt 2 := by rfl

@[simp, grind =] theorem rateBoundLowerBase_apply (t : ℝ) :
    rateBoundLowerBase t = Real.log (rhoOfX t / rhoStar) / Real.sqrt 2 := by rfl

theorem rateBoundLowerBase_zero : rateBoundLowerBase 0 = 0 := by
  rw [rateBoundLowerBase_apply, rhoOfX_zero, div_self rhoStar_ne_zero, Real.log_one, zero_div]

/-- Equivalence with the explicit hyperbolic form
$f(t) = (t - 2\log(\sqrt{e^t + 1} + 1) + 2\mathrm{arsinh}\, 1) / \sqrt{2}$. -/
theorem rateBoundLowerBase_eq_paper_form (t : ℝ) :
    rateBoundLowerBase t =
      (t - 2 * Real.log (Real.sqrt (Real.exp t + 1) + 1) + 2 * Real.arsinh 1) / Real.sqrt 2 := by
  have harsinh : Real.arsinh 1 = sStar / 2 := by
    rw [Real.arsinh, one_pow, show (1 : ℝ) + 1 = 2 by norm_num, add_comm (1 : ℝ) (Real.sqrt 2),
      ← exp_sStar_div_two, Real.log_exp]
  rw [rateBoundLowerBase_apply, Real.log_div (rhoOfX_pos t).ne' rhoStar_ne_zero,
    log_rhoOfX_eq, sub_eq_add_neg _ (Real.log rhoStar), ← sStar_eq_neg_log_rhoStar, harsinh]
  congr 1; ring

/-- Universal upper bound $\lambda_+(\boldsymbol{x}) = \max(0, x_0) + \max(0, x_1)$ on rate
functions. -/
noncomputable def universalRateUpper (x : R2) : ℝ := max 0 (x 0) + max 0 (x 1)

theorem universalRateUpper_def (x : R2) :
    universalRateUpper x = max 0 (x 0) + max 0 (x 1) := by rfl

@[simp, grind =] theorem universalRateUpper_apply (x : R2) :
    universalRateUpper x = max 0 (x 0) + max 0 (x 1) := by rfl

theorem universalRateUpper_zero : universalRateUpper 0 = 0 := by simp

/-- Universal lower bound $\lambda_-(\boldsymbol{x})$ on rate functions parametrized by the
self-dual free energy density $\sigma \in \mathbb{R}$. -/
noncomputable def universalRateLower (σ : ℝ) (x : R2) : ℝ :=
  max
    (max (rateBoundLowerBase (x 0) + rateBoundLowerBase (x 1))
      ((x 0 + x 1) + rateBoundLowerBase (-x 0) + rateBoundLowerBase (-x 1)))
    (max (-σ) ((x 0 + x 1) - σ))

theorem universalRateLower_def (σ : ℝ) (x : R2) :
    universalRateLower σ x =
      max
        (max (rateBoundLowerBase (x 0) + rateBoundLowerBase (x 1))
          ((x 0 + x 1) + rateBoundLowerBase (-x 0) + rateBoundLowerBase (-x 1)))
        (max (-σ) ((x 0 + x 1) - σ)) := by rfl

@[simp, grind =] theorem universalRateLower_apply (σ : ℝ) (x : R2) :
    universalRateLower σ x =
      max
        (max (rateBoundLowerBase (x 0) + rateBoundLowerBase (x 1))
          ((x 0 + x 1) + rateBoundLowerBase (-x 0) + rateBoundLowerBase (-x 1)))
        (max (-σ) ((x 0 + x 1) - σ)) := by rfl

namespace CrossingCorrelator

section UniversalBounds

variable {Δ : ℝ} (G : CrossingCorrelator Δ)

/-- **Finite-$\Delta$ Jensen lower bound**: for every crossing correlator and
$\boldsymbol{x} \in \mathbb{R}^2$,
$f(x_0) + f(x_1) \le \lambda(\boldsymbol{x})$. -/
theorem dynFreeEnergy_ge_rateBoundLowerBase (x : R2) :
    rateBoundLowerBase (x 0) + rateBoundLowerBase (x 1) ≤ G.dynFreeEnergy x := by
  set s₀ := Real.log (rhoOfX (x 0) / rhoStar)
  set s₁ := Real.log (rhoOfX (x 1) / rhoStar)
  let φ : R2 → ℝ := fun h ↦ s₀ * h 0 + s₁ * h 1
  have hint0 : Integrable (fun h : R2 ↦ h 0) (G.baseMeasure : Measure R2) := by
    simpa using G.integrable_moment 1 0
  have hint1 : Integrable (fun h : R2 ↦ h 1) (G.baseMeasure : Measure R2) := by
    simpa using G.integrable_moment 0 1
  have hφ_int : Integrable φ (G.baseMeasure : Measure R2) :=
    (hint0.const_mul s₀).add (hint1.const_mul s₁)
  have hexp_eq : (fun h : R2 ↦ Real.exp (φ h)) =
      fun h : R2 ↦ (rhoOfX (x 0) / rhoStar) ^ (h 0) * (rhoOfX (x 1) / rhoStar) ^ (h 1) := by
    ext h
    dsimp only [φ, s₀, s₁]
    rw [Real.rpow_def_of_pos (div_pos (rhoOfX_pos (x 0)) rhoStar_pos),
      Real.rpow_def_of_pos (div_pos (rhoOfX_pos (x 1)) rhoStar_pos), ← Real.exp_add]
  have hexp_int : Integrable (Real.exp ∘ φ) (G.baseMeasure : Measure R2) := by
    change Integrable (fun h : R2 ↦ Real.exp (φ h)) (G.baseMeasure : Measure R2)
    rw [hexp_eq]
    exact G.integrable_radial _ (rhoOfX_mem_Ioo (x 0)) _ (rhoOfX_mem_Ioo (x 1))
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hφ_int hexp_int
  change Real.exp (∫ h : R2, φ h ∂(G.baseMeasure : Measure R2)) ≤
    ∫ h : R2, Real.exp (φ h) ∂(G.baseMeasure : Measure R2) at hjensen
  have hint_φ : ∫ h : R2, φ h ∂(G.baseMeasure : Measure R2) =
      Δ * (rateBoundLowerBase (x 0) + rateBoundLowerBase (x 1)) := by
    have hm0 : ∫ h : R2, h 0 ∂(G.baseMeasure : Measure R2) = Δ / Real.sqrt 2 := by
      have h0 : G.pureMoment 1 = ∫ h : R2, h 0 ∂(G.baseMeasure : Measure R2) := by
        simpa using G.pureMoment_eq 1
      rw [← h0, G.pureMoment_one]
    have hm1 : ∫ h : R2, h 1 ∂(G.baseMeasure : Measure R2) = Δ / Real.sqrt 2 := by
      have h1 : G.moment rhoStar rhoStar 0 1 = ∫ h : R2, h 1 ∂(G.baseMeasure : Measure R2) := by
        simp
      rw [← h1, G.moment_selfDual_zero_one]
    dsimp only [φ]
    rw [integral_add (hint0.const_mul s₀) (hint1.const_mul s₁), integral_const_mul,
      integral_const_mul, hm0, hm1]
    simp only [rateBoundLowerBase_apply, s₀, s₁]
    ring
  have hrhs : ∫ h : R2, Real.exp (φ h) ∂(G.baseMeasure : Measure R2) = G.evalX x := by
    rw [hexp_eq, G.evalX_def, G.evalRho_def]
  rw [hint_φ, hrhs] at hjensen
  have hlog := Real.log_le_log (Real.exp_pos _) hjensen
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr G.dim_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ G.dim_pos.ne', one_mul] at hmul
  simpa only [G.dynFreeEnergy_def] using hmul

/-- Crossing-symmetrized finite-$\Delta$ Jensen lower bound:
$(x_0 + x_1) + f(-x_0) + f(-x_1) \le \lambda(\boldsymbol{x})$. -/
theorem dynFreeEnergy_ge_rateBoundLowerBase_crossing (x : R2) :
    (x 0 + x 1) + rateBoundLowerBase (-x 0) + rateBoundLowerBase (-x 1) ≤ G.dynFreeEnergy x := by
  have h := G.dynFreeEnergy_ge_rateBoundLowerBase (-x)
  simp only [PiLp.neg_apply] at h
  linarith [G.dynFreeEnergy_crossing x]

/-- The unnormalized self-dual correlator satisfies
$\widehat{\mathcal{G}}(\boldsymbol{\rho}_*) \ge 1$ due to the unit identity operator weight. -/
theorem one_le_unnormSelfDual : 1 ≤ G.unnormSelfDual := by
  have hprob : (G.baseMeasure : Measure R2).real {0} ≤ 1 := by
    simpa [measureReal_def] using
      ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : (G.baseMeasure : Measure R2) {0} ≤ 1)
  exact G.identity_lower.trans
    (mul_le_of_le_one_right G.unnormSelfDual_pos.le hprob)

/-- **Identity lower bound**: $-\Delta^{-1} \log \widehat{\mathcal{G}}(\boldsymbol{\rho}_*) \le
\lambda(\boldsymbol{x})$ for all $\boldsymbol{x} \in \mathbb{R}^2$. -/
theorem dynFreeEnergy_ge_neg_selfDual (x : R2) :
    -(Δ⁻¹ * Real.log G.unnormSelfDual) ≤ G.dynFreeEnergy x := by
  have hge : 1 ≤ G.unnormSelfDual * G.evalX x := by
    rw [← unnormEvalX_def]
    exact G.unnormEvalX_ge_one x
  have hlog : 0 ≤ Real.log (G.unnormSelfDual * G.evalX x) := by
    rw [← Real.log_one]
    exact Real.log_le_log zero_lt_one hge
  rw [Real.log_mul G.unnormSelfDual_pos.ne' (G.evalX_pos x).ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr G.dim_pos.le)
  rw [mul_zero, mul_add] at hmul
  rw [G.dynFreeEnergy_def]
  linarith

/-- Crossing-symmetrized identity lower bound:
$(x_0 + x_1) - \Delta^{-1} \log \widehat{\mathcal{G}}(\boldsymbol{\rho}_*) \le
\lambda(\boldsymbol{x})$. -/
theorem dynFreeEnergy_ge_crossing_sub_selfDual (x : R2) :
    (x 0 + x 1) - Δ⁻¹ * Real.log G.unnormSelfDual ≤ G.dynFreeEnergy x := by
  linarith [G.dynFreeEnergy_crossing x, G.dynFreeEnergy_ge_neg_selfDual (-x)]

/-- Combined finite-$\Delta$ universal lower and upper bounds on `G.dynFreeEnergy x`. -/
theorem dynFreeEnergy_universal_bounds (x : R2) :
    universalRateLower (Δ⁻¹ * Real.log G.unnormSelfDual) x ≤ G.dynFreeEnergy x ∧
      G.dynFreeEnergy x ≤ universalRateUpper x := by
  refine ⟨?_, G.dynFreeEnergy_le_max x⟩
  rw [universalRateLower_apply]
  exact max_le
    (max_le (G.dynFreeEnergy_ge_rateBoundLowerBase x)
      (G.dynFreeEnergy_ge_rateBoundLowerBase_crossing x))
    (max_le (G.dynFreeEnergy_ge_neg_selfDual x) (G.dynFreeEnergy_ge_crossing_sub_selfDual x))

end UniversalBounds

end CrossingCorrelator

/-- Unconditional universal bounds on any convergent subsequence of dynamical free energy
densities (holding regardless of whether the self-dual free energy density $\Sigma$ is finite or
$+\infty$). -/
theorem universal_rate_function_bound_uncond (H : HeavyingSequence) (φ : ℕ → ℕ)
    (f : C(R2, ℝ))
    (htend : Filter.Tendsto ((dynFreeEnergyRegX H.dim).regulatedSeq H.corr ∘ φ)
      Filter.atTop (𝓝 f)) (x : R2) :
    max (rateBoundLowerBase (x 0) + rateBoundLowerBase (x 1))
        ((x 0 + x 1) + rateBoundLowerBase (-x 0) + rateBoundLowerBase (-x 1)) ≤ f x ∧
      f x ≤ universalRateUpper x := by
  have hev := tendsto_eval_of_tendsto_dynFreeEnergyRegX htend x
  refine ⟨max_le ?_ ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds hev (Filter.Eventually.of_forall fun k ↦
      (H.corr (φ k)).dynFreeEnergy_ge_rateBoundLowerBase x)
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds hev (Filter.Eventually.of_forall fun k ↦
      (H.corr (φ k)).dynFreeEnergy_ge_rateBoundLowerBase_crossing x)
  · exact le_of_tendsto_of_tendsto hev tendsto_const_nhds (Filter.Eventually.of_forall fun k ↦
      (H.corr (φ k)).dynFreeEnergy_le_max x)

/-- Unconditional universal bounds for any accumulation point (`IsMaximallyHeavyObservable`) of
Regularization I. -/
theorem rateFunction_universal_bounds_uncond {H : HeavyingSequence} {f : C(R2, ℝ)}
    (hf : IsMaximallyHeavyObservable H (dynFreeEnergyRegX H.dim) f) (x : R2) :
    max (rateBoundLowerBase (x 0) + rateBoundLowerBase (x 1))
        ((x 0 + x 1) + rateBoundLowerBase (-x 0) + rateBoundLowerBase (-x 1)) ≤ f x ∧
      f x ≤ universalRateUpper x := by
  have hmet : MetrizableSpace C(R2, ℝ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  obtain ⟨φ, -, htend⟩ := (isMaximallyHeavyObservable_iff_subseq H _ f).mp hf
  exact universal_rate_function_bound_uncond H φ f htend x

/-- **Universal bounds on rate functions**: for any heavying sequence, convergent subsequence
$\varphi$ of dynamical free energy densities with limit $f \in C(\mathbb{R}^2, \mathbb{R})$, and
self-dual free energy limit $\Sigma = \lim_{k \to \infty} \Delta_{\varphi(k)}^{-1} \log
\widehat{\mathcal{G}}_{\varphi(k)}(\boldsymbol{\rho}_*) \in [-\infty, +\infty]$:
1. when $\Sigma = \sigma \in \mathbb{R}$ is finite, $\lambda_-(\sigma; \boldsymbol{x}) \le
   f(\boldsymbol{x}) \le \lambda_+(\boldsymbol{x})$ for all $\boldsymbol{x} \in \mathbb{R}^2$;
2. unconditionally (including $\Sigma = +\infty$), the Jensen and crossing-Jensen lower bounds and
   upper bound hold;
3. when $\Sigma = 0$, $\max(0, x_0 + x_1) \le f(\boldsymbol{x}) \le \lambda_+(\boldsymbol{x})$
   and along the diagonal $f(t, t) = \max(0, 2t)$ for all $t \in \mathbb{R}$. -/
theorem universal_rate_function_bound (H : HeavyingSequence) (φ : ℕ → ℕ)
    (f : C(R2, ℝ))
    (htend : Filter.Tendsto ((dynFreeEnergyRegX H.dim).regulatedSeq H.corr ∘ φ)
      Filter.atTop (𝓝 f))
    (S : EReal)
    (hS : Filter.Tendsto
      (fun k ↦ (((H.dim (φ k))⁻¹ * Real.log (H.corr (φ k)).unnormSelfDual : ℝ) : EReal))
      Filter.atTop (𝓝 S)) :
    (∀ σ : ℝ, S = (σ : EReal) →
      ∀ x : R2, universalRateLower σ x ≤ f x ∧ f x ≤ universalRateUpper x) ∧
    (∀ x : R2,
      max (rateBoundLowerBase (x 0) + rateBoundLowerBase (x 1))
        ((x 0 + x 1) + rateBoundLowerBase (-x 0) + rateBoundLowerBase (-x 1)) ≤ f x ∧
      f x ≤ universalRateUpper x) ∧
    (S = (0 : EReal) →
      (∀ x : R2, max 0 (x 0 + x 1) ≤ f x ∧ f x ≤ universalRateUpper x) ∧
      (∀ t : ℝ, f (vec2 t t) = max 0 (2 * t))) := by
  have hfin : ∀ σ : ℝ, S = (σ : EReal) →
      ∀ x : R2, universalRateLower σ x ≤ f x ∧ f x ≤ universalRateUpper x := by
    intro σ hS_eq x
    rw [hS_eq] at hS
    have hS_real : Filter.Tendsto
        (fun k ↦ (H.dim (φ k))⁻¹ * Real.log (H.corr (φ k)).unnormSelfDual)
        Filter.atTop (𝓝 σ) := EReal.tendsto_coe.mp hS
    have hev := tendsto_eval_of_tendsto_dynFreeEnergyRegX htend x
    have hlow_tend : Filter.Tendsto
        (fun k ↦ universalRateLower
          ((H.dim (φ k))⁻¹ * Real.log (H.corr (φ k)).unnormSelfDual) x)
        Filter.atTop (𝓝 (universalRateLower σ x)) := by
      simp only [universalRateLower_apply]
      exact tendsto_const_nhds.max (hS_real.neg.max (tendsto_const_nhds.sub hS_real))
    refine ⟨le_of_tendsto_of_tendsto hlow_tend hev (Filter.Eventually.of_forall fun k ↦
      ((H.corr (φ k)).dynFreeEnergy_universal_bounds x).1), ?_⟩
    exact (universal_rate_function_bound_uncond H φ f htend x).2
  refine ⟨hfin, universal_rate_function_bound_uncond H φ f htend, ?_⟩
  intro hS0
  have hzero : ∀ x : R2, max 0 (x 0 + x 1) ≤ f x ∧ f x ≤ universalRateUpper x := by
    intro x
    obtain ⟨hlo, hhi⟩ := hfin 0 hS0 x
    refine ⟨le_trans ?_ hlo, hhi⟩
    simp only [universalRateLower_apply, neg_zero, sub_zero]
    exact le_max_right _ _
  refine ⟨hzero, fun t ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hzero (vec2 t t)
  simp only [vec2_zero, vec2_one, universalRateUpper_apply] at hlo hhi
  have h2t : t + t = 2 * t := by ring
  have hmax : max 0 t + max 0 t = max 0 (2 * t) := by
    rcases le_total t 0 with ht | ht <;> simp [ht] <;> linarith
  rw [h2t] at hlo
  rw [hmax] at hhi
  exact le_antisymm hhi hlo

/-! ### 4. $\alpha$-local dynamical free energy densities and Regularization III -/

namespace CrossingCorrelator

section AlphaLocal

variable {Δ : ℝ} (G : CrossingCorrelator Δ)

/-- Fréchet derivative of `G.alphaLocalFreeEnergy α` at $\boldsymbol{x} \in \mathbb{R}^2$. -/
theorem hasFDerivAt_alphaLocalFreeEnergy (α : ℝ) (x : R2) :
    HasFDerivAt (G.alphaLocalFreeEnergy α)
      (innerSL ℝ (vec2
        (Δ⁻¹ * ((1 - rhoOfX ((Δ ^ α)⁻¹ * x 0)) / (1 + rhoOfX ((Δ ^ α)⁻¹ * x 0))) *
          G.moment (rhoOfX ((Δ ^ α)⁻¹ * x 0)) (rhoOfX ((Δ ^ α)⁻¹ * x 1)) 1 0)
        (Δ⁻¹ * ((1 - rhoOfX ((Δ ^ α)⁻¹ * x 1)) / (1 + rhoOfX ((Δ ^ α)⁻¹ * x 1))) *
          G.moment (rhoOfX ((Δ ^ α)⁻¹ * x 0)) (rhoOfX ((Δ ^ α)⁻¹ * x 1)) 0 1))) x := by
  have hΔα_pos : 0 < Δ ^ α := Real.rpow_pos_of_pos G.dim_pos α
  have heq : G.alphaLocalFreeEnergy α =
      fun y : R2 ↦ Δ ^ α * G.dynFreeEnergy ((Δ ^ α)⁻¹ • y) :=
    funext (G.alphaLocalFreeEnergy_eq_rescale α)
  rw [heq]
  have hlin : HasFDerivAt (fun y : R2 ↦ (Δ ^ α)⁻¹ • y)
      ((Δ ^ α)⁻¹ • ContinuousLinearMap.id ℝ R2) x :=
    (hasFDerivAt_id x).const_smul (Δ ^ α)⁻¹
  have hfd := ((G.hasFDerivAt_dynFreeEnergy ((Δ ^ α)⁻¹ • x)).comp x hlin).const_mul (Δ ^ α)
  refine hfd.congr_fderiv ?_
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, smul_eq_mul, PiLp.smul_apply, inner_smul_right]
  field_simp [hΔα_pos.ne']

private lemma hasDerivAt_alphaLocalFreeEnergy_fst (α x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ G.alphaLocalFreeEnergy α (vec2 t x₁))
      (Δ⁻¹ * ((1 - rhoOfX ((Δ ^ α)⁻¹ * x₀)) / (1 + rhoOfX ((Δ ^ α)⁻¹ * x₀))) *
        G.moment (rhoOfX ((Δ ^ α)⁻¹ * x₀)) (rhoOfX ((Δ ^ α)⁻¹ * x₁)) 1 0) x₀ := by
  have heq : (fun t ↦ G.alphaLocalFreeEnergy α (vec2 t x₁)) =
      fun t ↦ Δ ^ α * G.dynFreeEnergy (vec2 ((Δ ^ α)⁻¹ * t) ((Δ ^ α)⁻¹ * x₁)) := by
    ext t
    rw [G.alphaLocalFreeEnergy_eq_rescale]
    congr 2
    ext i
    fin_cases i <;> simp
  rw [heq]
  have hΔα_pos : 0 < Δ ^ α := Real.rpow_pos_of_pos G.dim_pos α
  have hlin : HasDerivAt (fun t : ℝ ↦ (Δ ^ α)⁻¹ * t) (Δ ^ α)⁻¹ x₀ := by
    simpa using (hasDerivAt_id x₀).const_mul (Δ ^ α)⁻¹
  have hd := ((G.hasDerivAt_dynFreeEnergy_fst ((Δ ^ α)⁻¹ * x₀) ((Δ ^ α)⁻¹ * x₁)).comp
    x₀ hlin).const_mul (Δ ^ α)
  refine hd.congr_deriv ?_
  calc Δ ^ α *
        (Δ⁻¹ * ((1 - rhoOfX ((Δ ^ α)⁻¹ * x₀)) / (1 + rhoOfX ((Δ ^ α)⁻¹ * x₀))) *
          G.moment (rhoOfX ((Δ ^ α)⁻¹ * x₀)) (rhoOfX ((Δ ^ α)⁻¹ * x₁)) 1 0 * (Δ ^ α)⁻¹)
      = (Δ ^ α * (Δ ^ α)⁻¹) *
          (Δ⁻¹ * ((1 - rhoOfX ((Δ ^ α)⁻¹ * x₀)) / (1 + rhoOfX ((Δ ^ α)⁻¹ * x₀))) *
            G.moment (rhoOfX ((Δ ^ α)⁻¹ * x₀)) (rhoOfX ((Δ ^ α)⁻¹ * x₁)) 1 0) := by ring
    _ = Δ⁻¹ * ((1 - rhoOfX ((Δ ^ α)⁻¹ * x₀)) / (1 + rhoOfX ((Δ ^ α)⁻¹ * x₀))) *
          G.moment (rhoOfX ((Δ ^ α)⁻¹ * x₀)) (rhoOfX ((Δ ^ α)⁻¹ * x₁)) 1 0 := by
        rw [mul_inv_cancel₀ hΔα_pos.ne', one_mul]

private lemma hasDerivAt_alphaLocalFreeEnergy_snd (α x₀ x₁ : ℝ) :
    HasDerivAt (fun t ↦ G.alphaLocalFreeEnergy α (vec2 x₀ t))
      (Δ⁻¹ * ((1 - rhoOfX ((Δ ^ α)⁻¹ * x₁)) / (1 + rhoOfX ((Δ ^ α)⁻¹ * x₁))) *
        G.moment (rhoOfX ((Δ ^ α)⁻¹ * x₀)) (rhoOfX ((Δ ^ α)⁻¹ * x₁)) 0 1) x₁ := by
  have heq : (fun t ↦ G.alphaLocalFreeEnergy α (vec2 x₀ t)) =
      fun t ↦ G.alphaLocalFreeEnergy α (vec2 t x₀) := by
    ext t
    rw [← chiralSwap_vec2 x₀ t, G.alphaLocalFreeEnergy_chiral]
  rw [heq, ← G.moment_chiral (rhoOfX ((Δ ^ α)⁻¹ * x₀)) (rhoOfX ((Δ ^ α)⁻¹ * x₁)) 0 1]
  exact G.hasDerivAt_alphaLocalFreeEnergy_fst α x₁ x₀

/-- First partial derivative $\partial_{\tilde{x}_0} \lambda(\alpha; \tilde{\boldsymbol{x}})$. -/
theorem partial_zero_alphaLocalFreeEnergy (α : ℝ) (x : R2) :
    deriv (fun t ↦ G.alphaLocalFreeEnergy α (vec2 t (x 1))) (x 0) =
      Δ⁻¹ * ((1 - rhoOfX ((Δ ^ α)⁻¹ * x 0)) / (1 + rhoOfX ((Δ ^ α)⁻¹ * x 0))) *
        G.moment (rhoOfX ((Δ ^ α)⁻¹ * x 0)) (rhoOfX ((Δ ^ α)⁻¹ * x 1)) 1 0 :=
  (G.hasDerivAt_alphaLocalFreeEnergy_fst α (x 0) (x 1)).deriv

/-- Second partial derivative $\partial_{\tilde{x}_1} \lambda(\alpha; \tilde{\boldsymbol{x}})$. -/
theorem partial_one_alphaLocalFreeEnergy (α : ℝ) (x : R2) :
    deriv (fun t ↦ G.alphaLocalFreeEnergy α (vec2 (x 0) t)) (x 1) =
      Δ⁻¹ * ((1 - rhoOfX ((Δ ^ α)⁻¹ * x 1)) / (1 + rhoOfX ((Δ ^ α)⁻¹ * x 1))) *
        G.moment (rhoOfX ((Δ ^ α)⁻¹ * x 0)) (rhoOfX ((Δ ^ α)⁻¹ * x 1)) 0 1 :=
  (G.hasDerivAt_alphaLocalFreeEnergy_snd α (x 0) (x 1)).deriv

/-- Uniform gradient bound $0 \le \partial_{\tilde{x}_i} \lambda(\alpha; \tilde{\boldsymbol{x}})
\le 1$ on $\mathbb{R}^2$ for all $\alpha \in \mathbb{R}$. -/
theorem alphaLocal_uniform_grad_bound (α : ℝ) (x : R2) :
    0 ≤ deriv (fun t ↦ G.alphaLocalFreeEnergy α (vec2 t (x 1))) (x 0) ∧
      deriv (fun t ↦ G.alphaLocalFreeEnergy α (vec2 t (x 1))) (x 0) ≤ 1 ∧
      0 ≤ deriv (fun t ↦ G.alphaLocalFreeEnergy α (vec2 (x 0) t)) (x 1) ∧
      deriv (fun t ↦ G.alphaLocalFreeEnergy α (vec2 (x 0) t)) (x 1) ≤ 1 := by
  have hb := G.uniform_grad_bound ((Δ ^ α)⁻¹ • x)
  rw [G.partial_zero_dynFreeEnergy, G.partial_one_dynFreeEnergy] at hb
  simp only [PiLp.smul_apply, smul_eq_mul] at hb
  rw [G.partial_zero_alphaLocalFreeEnergy, G.partial_one_alphaLocalFreeEnergy]
  exact hb

/-- Coordinatewise monotonicity of `G.alphaLocalFreeEnergy α` on $\mathbb{R}^2$. -/
theorem alphaLocalFreeEnergy_mono_coord (α : ℝ) {x y : R2} (hx₀ : x 0 ≤ y 0) (hx₁ : x 1 ≤ y 1) :
    G.alphaLocalFreeEnergy α x ≤ G.alphaLocalFreeEnergy α y := by
  have hΔα_pos : 0 < Δ ^ α := Real.rpow_pos_of_pos G.dim_pos α
  rw [G.alphaLocalFreeEnergy_eq_rescale, G.alphaLocalFreeEnergy_eq_rescale]
  refine mul_le_mul_of_nonneg_left (G.dynFreeEnergy_mono_coord ?_ ?_) hΔα_pos.le
  · simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hx₀ (inv_nonneg.mpr hΔα_pos.le)
  · simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hx₁ (inv_nonneg.mpr hΔα_pos.le)

/-- Global $L^1$ Lipschitz continuity of `G.alphaLocalFreeEnergy α` with constant $1$. -/
theorem abs_alphaLocalFreeEnergy_sub_le_l1 (α : ℝ) (x y : R2) :
    |G.alphaLocalFreeEnergy α x - G.alphaLocalFreeEnergy α y| ≤ |x 0 - y 0| + |x 1 - y 1| := by
  have hΔα_pos : 0 < Δ ^ α := Real.rpow_pos_of_pos G.dim_pos α
  rw [G.alphaLocalFreeEnergy_eq_rescale, G.alphaLocalFreeEnergy_eq_rescale, ← mul_sub, abs_mul,
    abs_of_pos hΔα_pos]
  have h := G.abs_dynFreeEnergy_sub_le_l1 ((Δ ^ α)⁻¹ • x) ((Δ ^ α)⁻¹ • y)
  simp only [PiLp.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hΔα_pos)] at h
  calc Δ ^ α * |G.dynFreeEnergy ((Δ ^ α)⁻¹ • x) - G.dynFreeEnergy ((Δ ^ α)⁻¹ • y)|
      ≤ Δ ^ α * ((Δ ^ α)⁻¹ * |x 0 - y 0| + (Δ ^ α)⁻¹ * |x 1 - y 1|) :=
        mul_le_mul_of_nonneg_left h hΔα_pos.le
    _ = |x 0 - y 0| + |x 1 - y 1| := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hΔα_pos.ne', one_mul, one_mul]

/-- Global Euclidean Lipschitz continuity of `G.alphaLocalFreeEnergy α` with constant $\sqrt{2}$. -/
theorem abs_alphaLocalFreeEnergy_sub_le_norm (α : ℝ) (x y : R2) :
    |G.alphaLocalFreeEnergy α x - G.alphaLocalFreeEnergy α y| ≤ Real.sqrt 2 * ‖x - y‖ := by
  have hΔα_pos : 0 < Δ ^ α := Real.rpow_pos_of_pos G.dim_pos α
  rw [G.alphaLocalFreeEnergy_eq_rescale, G.alphaLocalFreeEnergy_eq_rescale, ← mul_sub, abs_mul,
    abs_of_pos hΔα_pos]
  have h := G.abs_dynFreeEnergy_sub_le_norm ((Δ ^ α)⁻¹ • x) ((Δ ^ α)⁻¹ • y)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΔα_pos.le)] at h
  calc Δ ^ α * |G.dynFreeEnergy ((Δ ^ α)⁻¹ • x) - G.dynFreeEnergy ((Δ ^ α)⁻¹ • y)|
      ≤ Δ ^ α * (Real.sqrt 2 * ((Δ ^ α)⁻¹ * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left h hΔα_pos.le
    _ = Real.sqrt 2 * ‖x - y‖ := by field_simp [hΔα_pos.ne']

/-- Universal upper bound $\lambda(\alpha; \tilde{\boldsymbol{x}}) \le \max(0, \tilde{x}_0) +
\max(0, \tilde{x}_1)$ for all $\alpha \in \mathbb{R}$. -/
theorem alphaLocalFreeEnergy_le_max (α : ℝ) (x : R2) :
    G.alphaLocalFreeEnergy α x ≤ max 0 (x 0) + max 0 (x 1) := by
  have hΔα_pos : 0 < Δ ^ α := Real.rpow_pos_of_pos G.dim_pos α
  rw [G.alphaLocalFreeEnergy_eq_rescale]
  have h := G.dynFreeEnergy_le_max ((Δ ^ α)⁻¹ • x)
  simp only [PiLp.smul_apply, smul_eq_mul] at h
  have hm (t : ℝ) : Δ ^ α * max 0 ((Δ ^ α)⁻¹ * t) = max 0 t := by
    rw [mul_max_of_nonneg _ _ hΔα_pos.le, mul_zero, ← mul_assoc, mul_inv_cancel₀ hΔα_pos.ne',
      one_mul]
  calc Δ ^ α * G.dynFreeEnergy ((Δ ^ α)⁻¹ • x)
      ≤ Δ ^ α * (max 0 ((Δ ^ α)⁻¹ * x 0) + max 0 ((Δ ^ α)⁻¹ * x 1)) :=
        mul_le_mul_of_nonneg_left h hΔα_pos.le
    _ = max 0 (x 0) + max 0 (x 1) := by rw [mul_add, hm (x 0), hm (x 1)]

/-- Pointwise $L^1$ norm bound $|\lambda(\alpha; \tilde{\boldsymbol{x}})| \le |\tilde{x}_0| +
|\tilde{x}_1|$. -/
theorem abs_alphaLocalFreeEnergy_le_l1 (α : ℝ) (x : R2) :
    |G.alphaLocalFreeEnergy α x| ≤ |x 0| + |x 1| := by
  simpa only [G.alphaLocalFreeEnergy_zero α, sub_zero, PiLp.zero_apply] using
    G.abs_alphaLocalFreeEnergy_sub_le_l1 α x 0

/-- **Compact boundedness of $\alpha$-local dynamical free energy densities**: on every compact
subset $A \subset \mathbb{R}^2$, $|\lambda(\alpha; \tilde{\boldsymbol{x}})| \le M_A$ uniformly in
$\alpha \in \mathbb{R}$, $\Delta > 0$, `G : CrossingCorrelator Δ`, and
$\tilde{\boldsymbol{x}} \in A$. -/
theorem alphaLocalFreeEnergy_compactBound (α : ℝ) {A : Set R2} (hA : IsCompact A)
    {x : R2} (hx : x ∈ A) :
    |G.alphaLocalFreeEnergy α x| ≤ sSup ((fun y : R2 ↦ |y 0| + |y 1|) '' A) := by
  have hcont : Continuous (fun y : R2 ↦ |y 0| + |y 1|) :=
    (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)).add
      (continuous_abs.comp (PiLp.continuous_apply 2 _ 1))
  have hbdd : BddAbove ((fun y : R2 ↦ |y 0| + |y 1|) '' A) := (hA.image hcont).bddAbove
  exact (G.abs_alphaLocalFreeEnergy_le_l1 α x).trans (le_csSup hbdd ⟨x, hx, rfl⟩)

/-- **Uniform equicontinuity of $\alpha$-local dynamical free energy densities**: for arbitrary
$\alpha \in \mathbb{R}$ and $\varepsilon > 0$, $\delta = \varepsilon / \sqrt{2} > 0$ satisfies
$|\lambda(\alpha; \tilde{\boldsymbol{x}}) - \lambda(\alpha; \tilde{\boldsymbol{y}})| <
\varepsilon$ whenever $\|\tilde{\boldsymbol{x}} - \tilde{\boldsymbol{y}}\| < \delta$, uniformly
in $\Delta > 0$ and `G : CrossingCorrelator Δ`. -/
theorem alphaLocalFreeEnergy_uniformEquicontinuous (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < ε / Real.sqrt 2 ∧
      ∀ (Δ : ℝ), 0 < Δ → ∀ (G : CrossingCorrelator Δ) (x y : R2),
        ‖x - y‖ < ε / Real.sqrt 2 →
          |G.alphaLocalFreeEnergy α x - G.alphaLocalFreeEnergy α y| < ε := by
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  refine ⟨div_pos hε h2pos, fun Δ _ G x y hxy ↦ ?_⟩
  calc |G.alphaLocalFreeEnergy α x - G.alphaLocalFreeEnergy α y|
      ≤ Real.sqrt 2 * ‖x - y‖ := G.abs_alphaLocalFreeEnergy_sub_le_norm α x y
    _ < Real.sqrt 2 * (ε / Real.sqrt 2) := mul_lt_mul_of_pos_left hxy h2pos
    _ = ε := mul_div_cancel₀ ε h2pos.ne'

/-- Jensen lower bound on the rescaled OPE moment generating function:
$\exp((c_0 + c_1) / \sqrt{2}) \le M_\nu(\boldsymbol{c})$ for all $c_0, c_1 < \Delta s_{\max}$. -/
theorem mgfRescaled_ge_exp_mean {c : R2} (hc₀ : c 0 < Δ * sMax) (hc₁ : c 1 < Δ * sMax) :
    Real.exp ((c 0 + c 1) / Real.sqrt 2) ≤ G.mgfRescaled c := by
  have hint0_base : Integrable (fun h : R2 ↦ h 0) (G.baseMeasure : Measure R2) := by
    simpa using G.integrable_moment 1 0
  have hint1_base : Integrable (fun h : R2 ↦ h 1) (G.baseMeasure : Measure R2) := by
    simpa using G.integrable_moment 0 1
  have hmeas_map : AEMeasurable (fun h : R2 ↦ Δ⁻¹ • h) (G.baseMeasure : Measure R2) :=
    (continuous_const_smul Δ⁻¹).measurable.aemeasurable
  have hint0 : Integrable (fun η : R2 ↦ η 0) (G.rescaledMeasure : Measure R2) := by
    rw [G.toMeasure_rescaledMeasure, integrable_map_measure
      (PiLp.continuous_apply 2 _ 0).aestronglyMeasurable hmeas_map]
    simpa only [Function.comp_def, PiLp.smul_apply, smul_eq_mul] using hint0_base.const_mul Δ⁻¹
  have hint1 : Integrable (fun η : R2 ↦ η 1) (G.rescaledMeasure : Measure R2) := by
    rw [G.toMeasure_rescaledMeasure, integrable_map_measure
      (PiLp.continuous_apply 2 _ 1).aestronglyMeasurable hmeas_map]
    simpa only [Function.comp_def, PiLp.smul_apply, smul_eq_mul] using hint1_base.const_mul Δ⁻¹
  let ψ : R2 → ℝ := fun η ↦ ⟪c, η⟫_ℝ
  have hψ_eq : ψ = fun η ↦ c 0 * η 0 + c 1 * η 1 := by
    ext η; dsimp only [ψ]; exact r2_inner_eq c η
  have hψ_int : Integrable ψ (G.rescaledMeasure : Measure R2) := by
    rw [hψ_eq]
    exact (hint0.const_mul (c 0)).add (hint1.const_mul (c 1))
  have hexp_int : Integrable (Real.exp ∘ ψ) (G.rescaledMeasure : Measure R2) :=
    G.integrable_exp_inner_rescaledMeasure hc₀ hc₁
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hψ_int hexp_int
  have hm0 : ∫ η : R2, η 0 ∂(G.rescaledMeasure : Measure R2) = (Real.sqrt 2)⁻¹ := by
    rw [G.toMeasure_rescaledMeasure, integral_map hmeas_map
      (PiLp.continuous_apply 2 _ 0).aestronglyMeasurable]
    have h0 : ∫ h : R2, h 0 ∂(G.baseMeasure : Measure R2) = Δ / Real.sqrt 2 := by
      have hp : G.pureMoment 1 = ∫ h : R2, h 0 ∂(G.baseMeasure : Measure R2) := by
        simpa using G.pureMoment_eq 1
      rw [← hp, G.pureMoment_one]
    simp only [PiLp.smul_apply, smul_eq_mul, integral_const_mul, h0, div_eq_mul_inv]
    rw [← mul_assoc, inv_mul_cancel₀ G.dim_pos.ne', one_mul]
  have hm1 : ∫ η : R2, η 1 ∂(G.rescaledMeasure : Measure R2) = (Real.sqrt 2)⁻¹ := by
    rw [G.toMeasure_rescaledMeasure, integral_map hmeas_map
      (PiLp.continuous_apply 2 _ 1).aestronglyMeasurable]
    have h1 : ∫ h : R2, h 1 ∂(G.baseMeasure : Measure R2) = Δ / Real.sqrt 2 := by
      have hm : G.moment rhoStar rhoStar 0 1 = ∫ h : R2, h 1 ∂(G.baseMeasure : Measure R2) := by
        simp
      rw [← hm, G.moment_selfDual_zero_one]
    simp only [PiLp.smul_apply, smul_eq_mul, integral_const_mul, h1, div_eq_mul_inv]
    rw [← mul_assoc, inv_mul_cancel₀ G.dim_pos.ne', one_mul]
  have hint_ψ : ∫ η : R2, ψ η ∂(G.rescaledMeasure : Measure R2) =
      (c 0 + c 1) / Real.sqrt 2 := by
    rw [hψ_eq, integral_add (hint0.const_mul (c 0)) (hint1.const_mul (c 1)),
      integral_const_mul, integral_const_mul, hm0, hm1]
    ring
  rw [G.mgfRescaled_def]
  change Real.exp (∫ η : R2, ψ η ∂(G.rescaledMeasure : Measure R2)) ≤
    ∫ η : R2, Real.exp (ψ η) ∂(G.rescaledMeasure : Measure R2) at hjensen
  rwa [hint_ψ] at hjensen

end AlphaLocal

end CrossingCorrelator

/-- Uniform equicontinuity of any sequence of $\alpha$-local dynamical free energy densities in
$C(\mathbb{R}^2, \mathbb{R})$. -/
theorem uniformEquicontinuous_alphaLocalFreeEnergyReg (α : ℝ) (Δ : ℕ → ℝ)
    (G : ∀ n, CrossingCorrelator (Δ n)) :
    UniformEquicontinuous
      (fun n (x : R2) ↦ ((alphaLocalFreeEnergyReg α Δ).regulatedSeq G n) x) := by
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨hδ_pos, hδ⟩ := CrossingCorrelator.alphaLocalFreeEnergy_uniformEquicontinuous α hε
  refine ⟨ε / Real.sqrt 2, hδ_pos, fun x y hxy n ↦ ?_⟩
  rw [Real.dist_eq, Regularization.regulatedSeq_apply, alphaLocalFreeEnergyReg_map,
    ContinuousMap.coe_mk]
  rw [dist_eq_norm] at hxy
  exact hδ (Δ n) (G n).dim_pos (G n) x y hxy

/-- Equicontinuity of any sequence of $\alpha$-local dynamical free energy densities in
$C(\mathbb{R}^2, \mathbb{R})$. -/
theorem equicontinuous_alphaLocalFreeEnergyReg (α : ℝ) (Δ : ℕ → ℝ)
    (G : ∀ n, CrossingCorrelator (Δ n)) :
    Equicontinuous (fun n ↦ ⇑((alphaLocalFreeEnergyReg α Δ).regulatedSeq G n)) :=
  (uniformEquicontinuous_alphaLocalFreeEnergyReg α Δ G).equicontinuous

/-- Relative compactness in $C(\mathbb{R}^2, \mathbb{R})$ of any sequence of $\alpha$-local
dynamical free energy densities. -/
theorem isCompact_closure_range_alphaLocalFreeEnergyReg (α : ℝ) (Δ : ℕ → ℝ)
    (G : ∀ n, CrossingCorrelator (Δ n)) :
    IsCompact (closure (Set.range ((alphaLocalFreeEnergyReg α Δ).regulatedSeq G))) := by
  refine isCompact_closure_range_of_locallyBounded_uniformlyEquicontinuous _ ?_ ?_
  · intro A hA
    rcases A.eq_empty_or_nonempty with rfl | ⟨_, _⟩
    · exact ⟨0, fun _ _ hx ↦ False.elim (Set.notMem_empty _ hx)⟩
    · refine ⟨sSup ((fun y : R2 ↦ |y 0| + |y 1|) '' A), fun n x hx ↦ ?_⟩
      rw [Regularization.regulatedSeq_apply, alphaLocalFreeEnergyReg_map, ContinuousMap.coe_mk]
      exact (G n).alphaLocalFreeEnergy_compactBound α hA hx
  · intro ε hε
    obtain ⟨hδ_pos, hδ⟩ := CrossingCorrelator.alphaLocalFreeEnergy_uniformEquicontinuous α hε
    refine ⟨ε / Real.sqrt 2, hδ_pos, fun n x y hxy ↦ ?_⟩
    simp only [Regularization.regulatedSeq_apply, alphaLocalFreeEnergyReg_map, ContinuousMap.coe_mk]
    exact hδ (Δ n) (G n).dim_pos (G n) x y (dist_eq_norm x y ▸ hxy)

/-- **Goodness of Regularization III**: for arbitrary $\alpha \in \mathbb{R}$ and any dimension
sequence $\Delta$, `alphaLocalFreeEnergyReg α Δ` is a good regularization into
$C(\mathbb{R}^2, \mathbb{R})$. -/
theorem isGoodRegularization_alphaLocalFreeEnergyReg (α : ℝ) (Δ : ℕ → ℝ) :
    IsGoodRegularization Δ C(R2, ℝ) (alphaLocalFreeEnergyReg α Δ) := by
  rw [isGoodRegularization_iff]
  refine ⟨ContinuousMap.metrizableSpace_of_hemicompactSpace, ?_⟩
  intro _ _ G
  exact isCompact_closure_range_alphaLocalFreeEnergyReg α Δ G

/-- Subsequential locally uniform convergence for the $\alpha$-local dynamical free energy density
of any heavying sequence. -/
theorem exists_subseq_tendsto_alphaLocalFreeEnergyReg (α : ℝ) (H : HeavyingSequence) :
    ∃ (f : C(R2, ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (fun k ↦ (alphaLocalFreeEnergyReg α H.dim).regulatedSeq H.corr (φ k))
        Filter.atTop (𝓝 f) ∧
      TendstoLocallyUniformly (fun k x ↦ (H.corr (φ k)).alphaLocalFreeEnergy α x)
        f Filter.atTop ∧
      ∀ A : Set R2, IsCompact A →
        TendstoUniformlyOn (fun k x ↦ (H.corr (φ k)).alphaLocalFreeEnergy α x)
          f Filter.atTop A := by
  obtain ⟨_, f, φ, hφ, htend, hloc, huni⟩ := arzelaAscoli_of_locallyBounded_uniformlyEquicontinuous
    ((alphaLocalFreeEnergyReg α H.dim).regulatedSeq H.corr)
    (fun A hA ↦ by
      rcases A.eq_empty_or_nonempty with rfl | ⟨_, _⟩
      · exact ⟨0, fun _ _ hx ↦ False.elim (Set.notMem_empty _ hx)⟩
      · refine ⟨sSup ((fun y : R2 ↦ |y 0| + |y 1|) '' A), fun n x hx ↦ ?_⟩
        rw [Regularization.regulatedSeq_apply, alphaLocalFreeEnergyReg_map, ContinuousMap.coe_mk]
        exact (H.corr n).alphaLocalFreeEnergy_compactBound α hA hx)
    (fun ε hε ↦ by
      obtain ⟨hδ_pos, hδ⟩ := CrossingCorrelator.alphaLocalFreeEnergy_uniformEquicontinuous α hε
      refine ⟨ε / Real.sqrt 2, hδ_pos, fun n x y hxy ↦ ?_⟩
      simp only [Regularization.regulatedSeq_apply, alphaLocalFreeEnergyReg_map,
        ContinuousMap.coe_mk]
      exact hδ (H.dim n) (H.dim_pos n) (H.corr n) x y (dist_eq_norm x y ▸ hxy))
  simp only [Regularization.regulatedSeq_apply, alphaLocalFreeEnergyReg_map, ContinuousMap.coe_mk]
    at hloc huni
  exact ⟨f, φ, hφ, htend, hloc, huni⟩

/-- Every heavying sequence admits a maximally heavy $\alpha$-local rate function in
$C(\mathbb{R}^2, \mathbb{R})$ for any $\alpha \in \mathbb{R}$. -/
theorem exists_rateFunction_alphaLocalFreeEnergyReg (α : ℝ) (H : HeavyingSequence) :
    ∃ f : C(R2, ℝ), IsMaximallyHeavyObservable H (alphaLocalFreeEnergyReg α H.dim) f :=
  (isGoodRegularization_alphaLocalFreeEnergyReg α H.dim).exists_isMaximallyHeavyObservable H

private lemma tendsto_eval_of_tendsto_alphaLocalFreeEnergyReg {α : ℝ} {H : HeavyingSequence}
    {φ : ℕ → ℕ} {f : C(R2, ℝ)}
    (htend : Filter.Tendsto ((alphaLocalFreeEnergyReg α H.dim).regulatedSeq H.corr ∘ φ)
      Filter.atTop (𝓝 f)) (z : R2) :
    Filter.Tendsto (fun k ↦ (H.corr (φ k)).alphaLocalFreeEnergy α z) Filter.atTop (𝓝 (f z)) := by
  simpa only [Function.comp_apply, Regularization.regulatedSeq_apply, alphaLocalFreeEnergyReg_map,
    ContinuousMap.coe_mk] using htend.eval_const z

section AlphaLocalRateFunctionProperties

variable {α : ℝ} {H : HeavyingSequence} {f : C(R2, ℝ)}

/-- Any $\alpha$-local rate function $f$ satisfies $f(\boldsymbol{0}) = 0$. -/
theorem alphaLocalRateFunction_apply_zero
    (hf : IsMaximallyHeavyObservable H (alphaLocalFreeEnergyReg α H.dim) f) : f 0 = 0 := by
  have hmet : MetrizableSpace C(R2, ℝ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  obtain ⟨φ, -, htend⟩ := (isMaximallyHeavyObservable_iff_subseq H _ f).mp hf
  have heval := tendsto_eval_of_tendsto_alphaLocalFreeEnergyReg htend 0
  have hconst : (fun k ↦ (H.corr (φ k)).alphaLocalFreeEnergy α 0) = fun _ ↦ (0 : ℝ) := by
    ext k; exact (H.corr (φ k)).alphaLocalFreeEnergy_zero α
  rw [hconst] at heval
  exact tendsto_nhds_unique heval tendsto_const_nhds

/-- Any $\alpha$-local rate function $f$ satisfies crossing symmetry
$f(\tilde{\boldsymbol{x}}) = (\tilde{x}_0 + \tilde{x}_1) + f(-\tilde{\boldsymbol{x}})$. -/
theorem alphaLocalRateFunction_crossing
    (hf : IsMaximallyHeavyObservable H (alphaLocalFreeEnergyReg α H.dim) f) (x : R2) :
    f x = (x 0 + x 1) + f (-x) := by
  have hmet : MetrizableSpace C(R2, ℝ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  obtain ⟨φ, -, htend⟩ := (isMaximallyHeavyObservable_iff_subseq H _ f).mp hf
  have hev1 := tendsto_eval_of_tendsto_alphaLocalFreeEnergyReg htend x
  have hev2 := tendsto_eval_of_tendsto_alphaLocalFreeEnergyReg htend (-x)
  have heq : (fun k ↦ (H.corr (φ k)).alphaLocalFreeEnergy α x) =
      fun k ↦ (x 0 + x 1) + (H.corr (φ k)).alphaLocalFreeEnergy α (-x) := by
    ext k; exact (H.corr (φ k)).alphaLocalFreeEnergy_crossing α x
  rw [heq] at hev1
  exact tendsto_nhds_unique hev1 (hev2.const_add (x 0 + x 1))

/-- Any $\alpha$-local rate function $f$ is chirally symmetric:
$f(\tilde{\bar{x}}, \tilde{x}) = f(\tilde{x}, \tilde{\bar{x}})$. -/
theorem alphaLocalRateFunction_chiral
    (hf : IsMaximallyHeavyObservable H (alphaLocalFreeEnergyReg α H.dim) f) (x : R2) :
    f (chiralSwap x) = f x := by
  have hmet : MetrizableSpace C(R2, ℝ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  obtain ⟨φ, -, htend⟩ := (isMaximallyHeavyObservable_iff_subseq H _ f).mp hf
  have hev1 := tendsto_eval_of_tendsto_alphaLocalFreeEnergyReg htend (chiralSwap x)
  have hev2 := tendsto_eval_of_tendsto_alphaLocalFreeEnergyReg htend x
  have heq : (fun k ↦ (H.corr (φ k)).alphaLocalFreeEnergy α (chiralSwap x)) =
      fun k ↦ (H.corr (φ k)).alphaLocalFreeEnergy α x := by
    ext k; exact (H.corr (φ k)).alphaLocalFreeEnergy_chiral α x
  rw [heq] at hev1
  exact tendsto_nhds_unique hev1 hev2

/-- Any $\alpha$-local rate function $f$ is coordinatewise monotone. -/
theorem alphaLocalRateFunction_mono_coord
    (hf : IsMaximallyHeavyObservable H (alphaLocalFreeEnergyReg α H.dim) f)
    {x y : R2} (hx₀ : x 0 ≤ y 0) (hx₁ : x 1 ≤ y 1) : f x ≤ f y := by
  have hmet : MetrizableSpace C(R2, ℝ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  obtain ⟨φ, -, htend⟩ := (isMaximallyHeavyObservable_iff_subseq H _ f).mp hf
  exact le_of_tendsto_of_tendsto (tendsto_eval_of_tendsto_alphaLocalFreeEnergyReg htend x)
    (tendsto_eval_of_tendsto_alphaLocalFreeEnergyReg htend y)
    (Filter.Eventually.of_forall fun k ↦
      (H.corr (φ k)).alphaLocalFreeEnergy_mono_coord α hx₀ hx₁)

/-- Any $\alpha$-local rate function $f$ is $1$-Lipschitz in the $L^1$ norm:
$|f(\tilde{\boldsymbol{x}}) - f(\tilde{\boldsymbol{y}})| \le |\tilde{x}_0 - \tilde{y}_0| +
|\tilde{x}_1 - \tilde{y}_1|$. -/
theorem abs_alphaLocalRateFunction_sub_le_l1
    (hf : IsMaximallyHeavyObservable H (alphaLocalFreeEnergyReg α H.dim) f) (x y : R2) :
    |f x - f y| ≤ |x 0 - y 0| + |x 1 - y 1| := by
  have hmet : MetrizableSpace C(R2, ℝ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  obtain ⟨φ, -, htend⟩ := (isMaximallyHeavyObservable_iff_subseq H _ f).mp hf
  have hev : Filter.Tendsto
      (fun k ↦ |(H.corr (φ k)).alphaLocalFreeEnergy α x -
        (H.corr (φ k)).alphaLocalFreeEnergy α y|)
      Filter.atTop (𝓝 |f x - f y|) :=
    ((tendsto_eval_of_tendsto_alphaLocalFreeEnergyReg htend x).sub
      (tendsto_eval_of_tendsto_alphaLocalFreeEnergyReg htend y)).abs
  exact le_of_tendsto hev (Filter.Eventually.of_forall fun k ↦
    (H.corr (φ k)).abs_alphaLocalFreeEnergy_sub_le_l1 α x y)

/-- Any $\alpha$-local rate function $f$ is $\sqrt{2}$-Lipschitz in the Euclidean norm. -/
theorem abs_alphaLocalRateFunction_sub_le_norm
    (hf : IsMaximallyHeavyObservable H (alphaLocalFreeEnergyReg α H.dim) f) (x y : R2) :
    |f x - f y| ≤ Real.sqrt 2 * ‖x - y‖ := by
  have hmet : MetrizableSpace C(R2, ℝ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  obtain ⟨φ, -, htend⟩ := (isMaximallyHeavyObservable_iff_subseq H _ f).mp hf
  have hev : Filter.Tendsto
      (fun k ↦ |(H.corr (φ k)).alphaLocalFreeEnergy α x -
        (H.corr (φ k)).alphaLocalFreeEnergy α y|)
      Filter.atTop (𝓝 |f x - f y|) :=
    ((tendsto_eval_of_tendsto_alphaLocalFreeEnergyReg htend x).sub
      (tendsto_eval_of_tendsto_alphaLocalFreeEnergyReg htend y)).abs
  exact le_of_tendsto hev (Filter.Eventually.of_forall fun k ↦
    (H.corr (φ k)).abs_alphaLocalFreeEnergy_sub_le_norm α x y)

end AlphaLocalRateFunctionProperties

/-- **Universal two-sided bounds on $\alpha$-local rate functions**: for any $\alpha > 0$,
heavying sequence $H$, and strictly increasing subsequence $\varphi$ such that
$\lambda_{\varphi(k)}(\alpha; \cdot) \to f$ in $C(\mathbb{R}^2, \mathbb{R})$,
$(\tilde{x}_0 + \tilde{x}_1) / 2 \le f(\tilde{\boldsymbol{x}}) \le \max(0, \tilde{x}_0) +
\max(0, \tilde{x}_1)$ for all $\tilde{\boldsymbol{x}} \in \mathbb{R}^2$. -/
theorem universal_bound_on_local_rate_func {α : ℝ} (hα : 0 < α) (H : HeavyingSequence)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (f : C(R2, ℝ))
    (htend : Filter.Tendsto ((alphaLocalFreeEnergyReg α H.dim).regulatedSeq H.corr ∘ φ)
      Filter.atTop (𝓝 f)) (x : R2) :
    (x 0 + x 1) / 2 ≤ f x ∧ f x ≤ max 0 (x 0) + max 0 (x 1) := by
  have heval := tendsto_eval_of_tendsto_alphaLocalFreeEnergyReg htend x
  have hup : f x ≤ max 0 (x 0) + max 0 (x 1) :=
    le_of_tendsto_of_tendsto heval tendsto_const_nhds (Filter.Eventually.of_forall fun k ↦
      (H.corr (φ k)).alphaLocalFreeEnergy_le_max α x)
  refine ⟨?_, hup⟩
  let err : ℕ → ℝ := fun n ↦
    (H.corr n).alphaLocalFreeEnergy α x -
      ((H.dim n) ^ (1 - α))⁻¹ *
        Real.log ((H.corr n).mgfRescaled (((H.dim n) ^ (1 - α) / Real.sqrt 2) • x))
  have herr_bigO : err =O[Filter.atTop] (fun n ↦ (H.dim n) ^ (-α)) :=
    H.coherentState_approx_isBigO hα x
  have hneg_pow : Filter.Tendsto (fun n ↦ (H.dim n) ^ (-α)) Filter.atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp H.dim_tendsto
  have herr_zero : Filter.Tendsto err Filter.atTop (𝓝 0) :=
    herr_bigO.trans_tendsto hneg_pow
  have herr_sub : Filter.Tendsto (fun k ↦ err (φ k)) Filter.atTop (𝓝 0) :=
    herr_zero.comp hφ.tendsto_atTop
  have hmgf_tend : Filter.Tendsto
      (fun k ↦ ((H.dim (φ k)) ^ (1 - α))⁻¹ *
        Real.log ((H.corr (φ k)).mgfRescaled (((H.dim (φ k)) ^ (1 - α) / Real.sqrt 2) • x)))
      Filter.atTop (𝓝 (f x)) := by
    have hdiff := heval.sub herr_sub
    rw [sub_zero] at hdiff
    exact hdiff.congr fun k ↦ by dsimp only [err]; ring
  have hdim_alpha : Filter.Tendsto (fun k ↦ (H.dim (φ k)) ^ α) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hα).comp (H.dim_tendsto.comp hφ.tendsto_atTop)
  have hev_lb : ∀ᶠ k in Filter.atTop,
      (x 0 + x 1) / 2 ≤ ((H.dim (φ k)) ^ (1 - α))⁻¹ *
        Real.log ((H.corr (φ k)).mgfRescaled (((H.dim (φ k)) ^ (1 - α) / Real.sqrt 2) • x)) := by
    filter_upwards [hdim_alpha.eventually_gt_atTop
      (max |x 0| |x 1| / (Real.sqrt 2 * sMax))] with k hk
    set Δ := H.dim (φ k)
    have hΔ_pos : 0 < Δ := H.dim_pos (φ k)
    have hΔα_pos : 0 < Δ ^ α := Real.rpow_pos_of_pos hΔ_pos α
    have hΔ1α_pos : 0 < Δ ^ (1 - α) := Real.rpow_pos_of_pos hΔ_pos (1 - α)
    have hpow : Δ ^ (1 - α) * Δ ^ α = Δ := by
      rw [← Real.rpow_add hΔ_pos, sub_add_cancel, Real.rpow_one]
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hcoord (i : Fin 2) :
        (((Δ ^ (1 - α) / Real.sqrt 2) • x) i) < Δ * sMax := by
      have hi_le : x i ≤ max |x 0| |x 1| := by
        fin_cases i
        · exact (le_abs_self _).trans (le_max_left _ _)
        · exact (le_abs_self _).trans (le_max_right _ _)
      have hmax_lt : max |x 0| |x 1| < Real.sqrt 2 * sMax * Δ ^ α := by
        have h1 : max |x 0| |x 1| / (Real.sqrt 2 * sMax) < Δ ^ α := hk
        rw [div_lt_iff₀ (mul_pos h2pos sMax_pos), mul_comm] at h1
        exact h1
      simp only [PiLp.smul_apply, smul_eq_mul]
      calc Δ ^ (1 - α) / Real.sqrt 2 * x i
          ≤ Δ ^ (1 - α) / Real.sqrt 2 * max |x 0| |x 1| :=
            mul_le_mul_of_nonneg_left hi_le (div_nonneg hΔ1α_pos.le h2pos.le)
        _ < Δ ^ (1 - α) / Real.sqrt 2 * (Real.sqrt 2 * sMax * Δ ^ α) :=
            mul_lt_mul_of_pos_left hmax_lt (div_pos hΔ1α_pos h2pos)
        _ = Δ * sMax := by
            field_simp [h2pos.ne']
            rw [mul_right_comm, hpow, mul_comm]
    have hc0 := hcoord 0
    have hc1 := hcoord 1
    have hj := (H.corr (φ k)).mgfRescaled_ge_exp_mean hc0 hc1
    have hlog := Real.log_le_log (Real.exp_pos _) hj
    rw [Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hΔ1α_pos.le)
    refine le_trans (le_of_eq ?_) hmul
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp [hΔ1α_pos.ne', h2pos.ne']
    rw [Real.sq_sqrt two_pos.le]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hmgf_tend hev_lb

/-- **Universal two-sided bounds for $\alpha$-local maximally heavy observables**: for any
$\alpha > 0$ and any accumulation point $f$ of `alphaLocalFreeEnergyReg α H.dim`,
$(\tilde{x}_0 + \tilde{x}_1) / 2 \le f(\tilde{\boldsymbol{x}}) \le \max(0, \tilde{x}_0) +
\max(0, \tilde{x}_1)$ for all $\tilde{\boldsymbol{x}} \in \mathbb{R}^2$. -/
theorem IsMaximallyHeavyObservable.universal_bound_on_local_rate_func {α : ℝ} (hα : 0 < α)
    {H : HeavyingSequence} {f : C(R2, ℝ)}
    (hf : IsMaximallyHeavyObservable H (alphaLocalFreeEnergyReg α H.dim) f) (x : R2) :
    (x 0 + x 1) / 2 ≤ f x ∧ f x ≤ max 0 (x 0) + max 0 (x 1) := by
  have hmet : MetrizableSpace C(R2, ℝ) := ContinuousMap.metrizableSpace_of_hemicompactSpace
  obtain ⟨φ, hφ, htend⟩ := (isMaximallyHeavyObservable_iff_subseq H _ f).mp hf
  exact Papers.arxiv_2603_28853.universal_bound_on_local_rate_func hα H φ hφ f htend x

end Papers.arxiv_2603_28853
