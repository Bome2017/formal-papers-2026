module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tue Do, Daniel Alabi, "Diffusion
   Sensitivity Geometry and Strong Duality for Optimal Privacy-Utility Tradeoffs",
   arXiv:2610.28991 (v1), https://arxiv.org/abs/2610.28991. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2610_28991.Sensitivity
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Conditional Channel Capacity and Gaussian Binary Channel Reduction

This module formalizes Section 6.1 and the channel-reduction portion of Section 6.2 of
*Diffusion Sensitivity Geometry and Strong Duality for Optimal Privacy-Utility Tradeoffs*
(`arXiv:2610.28991v1`), using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Channel capacity, data processing, and MI-DP reduction (`eq:capacity`)**:
   - `channelCapacity` of $W : \alpha \leadsto \Omega$ and `miDPValue` of
     $M : \alpha^N \leadsto \Omega$.
   - Data-processing inequalities `channelMutualInfo_comp_le` and `channelMutualInfo_map_le`.
   - Equivalence `miDPValue_eq_iSup_channelCapacity` and `isMIDP_iff_forall_channelCapacity_le`.
2. **Binary universal cap and symmetric Gaussian binary channel reduction**:
   - Universal binary channel bound `channelMutualInfo_bool_le_log_two` ($I(\pi, W) \le \log 2$).
   - `gaussianBinaryChannel`, `gaussianBinaryChannel1D`, `binaryCapacityReal`,
     `extendedMahalanobis`, and `psiExt`.
   - Exact capacity theorems `channelCapacity_gaussianBinaryChannel1D` and
     `channelCapacity_gaussianBinaryChannel`.

## Main declarations

* `Papers.«arxiv-2610.28991».channelCapacity`, `Papers.«arxiv-2610.28991».miDPValue`,
  `Papers.«arxiv-2610.28991».channelMutualInfo_comp_le`,
  `Papers.«arxiv-2610.28991».channelMutualInfo_map_le`,
  `Papers.«arxiv-2610.28991».miDPValue_eq_iSup_channelCapacity`,
  `Papers.«arxiv-2610.28991».isMIDP_iff_forall_channelCapacity_le`.
* `Papers.«arxiv-2610.28991».channelMutualInfo_bool_le_log_two`,
  `Papers.«arxiv-2610.28991».channelCapacity_bool_le_log_two`.
* `Papers.«arxiv-2610.28991».gaussianBinaryChannel`,
  `Papers.«arxiv-2610.28991».gaussianBinaryChannel1D`,
  `Papers.«arxiv-2610.28991».binaryCapacityReal`,
  `Papers.«arxiv-2610.28991».extendedMahalanobis`, `Papers.«arxiv-2610.28991».psiExt`,
  `Papers.«arxiv-2610.28991».channelCapacity_gaussianBinaryChannel1D`,
  `Papers.«arxiv-2610.28991».channelCapacity_gaussianBinaryChannel`.

## Source correspondence

* Section 6.1 (`\label{sec:mi-dp}`, `\label{eq:midpdef}`, `\label{eq:capacity}`):
  `channelCapacity`, `miDPValue`, `miDPValue_eq_iSup_channelCapacity`,
  `isMIDP_iff_forall_channelCapacity_le`.
* Section 6.2 (`\label{eq:binarycapacity}`, singular extension):
  `channelMutualInfo_bool_le_log_two`, `gaussianBinaryChannel`, `gaussianBinaryChannel1D`,
  `binaryCapacityReal`, `extendedMahalanobis`, `psiExt`,
  `channelCapacity_gaussianBinaryChannel1D`, `channelCapacity_gaussianBinaryChannel`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology MatrixOrder

namespace Papers.arxiv_2610_28991

/-! ### 1. Channel capacity, data processing, and MI-DP reduction -/

section ChannelCapacityAndMIDP

/-- Shannon channel capacity $\mathsf{C}(W) = \sup_{\pi} I(\pi, W)$ over all input probability
measures $\pi$ on $\alpha$. -/
@[expose] noncomputable def channelCapacity {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (W : Kernel α Ω) : ℝ≥0∞ :=
  ⨆ (p : Measure α) (_ : IsProbabilityMeasure p), channelMutualInfo p W

lemma channelCapacity_def {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (W : Kernel α Ω) :
    channelCapacity W = ⨆ (p : Measure α) (_ : IsProbabilityMeasure p), channelMutualInfo p W :=
  rfl

lemma channelMutualInfo_le_channelCapacity {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (W : Kernel α Ω) (p : Measure α) [IsProbabilityMeasure p] :
    channelMutualInfo p W ≤ channelCapacity W :=
  le_iSup₂ (f := fun μ (_ : IsProbabilityMeasure μ) ↦ channelMutualInfo μ W) p inferInstance

@[simp, grind =]
lemma channelCapacity_le_iff {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (W : Kernel α Ω) {c : ℝ≥0∞} :
    channelCapacity W ≤ c ↔
      ∀ (p : Measure α) [IsProbabilityMeasure p], channelMutualInfo p W ≤ c :=
  iSup₂_le_iff

@[simp, grind =]
lemma channelCapacity_const {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] :
    channelCapacity (Kernel.const α ν) = 0 := by
  refine le_antisymm ?_ (zero_le (a := channelCapacity (Kernel.const α ν)))
  rw [channelCapacity_le_iff]
  intro p _
  simp [channelMutualInfo_const]

/-- Worst-case conditional mutual information
$\mathcal{I}(M) = \sup_{P_X} \max_{i} I(X_i; M(X) \mid X_{-i})$. -/
@[expose] noncomputable def miDPValue {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace α] [Nonempty α] {N : ℕ} (M : Kernel (Fin N → α) Ω) : ℝ≥0∞ :=
  ⨆ (P_X : Measure (Fin N → α)) (_ : IsProbabilityMeasure P_X) (i : Fin N),
    condMutualInfo P_X M i

lemma miDPValue_def {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace α] [Nonempty α] {N : ℕ} (M : Kernel (Fin N → α) Ω) :
    miDPValue M = ⨆ (P_X : Measure (Fin N → α)) (_ : IsProbabilityMeasure P_X) (i : Fin N),
      condMutualInfo P_X M i := rfl

lemma condMutualInfo_le_miDPValue {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace α] [Nonempty α] {N : ℕ} (M : Kernel (Fin N → α) Ω)
    (P_X : Measure (Fin N → α)) [IsProbabilityMeasure P_X] (i : Fin N) :
    condMutualInfo P_X M i ≤ miDPValue M :=
  le_iSup_of_le P_X <| le_iSup_of_le inferInstance <| le_iSup (fun j ↦ condMutualInfo P_X M j) i

@[simp, grind =]
lemma miDPValue_le_iff {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace α] [Nonempty α] {N : ℕ} (M : Kernel (Fin N → α) Ω) {c : ℝ≥0∞} :
    miDPValue M ≤ c ↔
      ∀ (P_X : Measure (Fin N → α)) [IsProbabilityMeasure P_X] (i : Fin N),
        condMutualInfo P_X M i ≤ c := by
  simp only [miDPValue_def, iSup_le_iff]

/-- **Channel data-processing inequality (Markov kernel post-composition)**. -/
theorem channelMutualInfo_comp_le {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (p : Measure α) [IsProbabilityMeasure p]
    (κ₁ : Kernel α β) [IsMarkovKernel κ₁] (κ₂ : Kernel β γ) [IsMarkovKernel κ₂] :
    channelMutualInfo p (κ₂ ∘ₖ κ₁) ≤ channelMutualInfo p κ₁ := by
  rw [channelMutualInfo_eq_klDiv_compProd_prod, channelMutualInfo_eq_klDiv_compProd_prod,
    ← Measure.comp_assoc, Measure.prod_comp_right, ← Measure.parallelComp_comp_compProd]
  exact klDiv_comp_right_le (p ⊗ₘ κ₁) (p.prod (κ₁ ∘ₘ p)) (Kernel.id ∥ₖ κ₂)

theorem channelCapacity_comp_le {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ₁ : Kernel α β) [IsMarkovKernel κ₁]
    (κ₂ : Kernel β γ) [IsMarkovKernel κ₂] :
    channelCapacity (κ₂ ∘ₖ κ₁) ≤ channelCapacity κ₁ := by
  rw [channelCapacity_le_iff]
  intro p _
  exact (channelMutualInfo_comp_le p κ₁ κ₂).trans (channelMutualInfo_le_channelCapacity κ₁ p)

/-- **Channel data-processing inequality (deterministic post-processing)**. -/
theorem channelMutualInfo_map_le {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (p : Measure α) [IsProbabilityMeasure p]
    (κ : Kernel α β) [IsMarkovKernel κ] {f : β → γ} (hf : Measurable f) :
    channelMutualInfo p (κ.map f) ≤ channelMutualInfo p κ := by
  rw [channelMutualInfo_def, channelMutualInfo_def, Measure.compProd_map hf]
  exact mutualInfo_map_prodMap_le (p ⊗ₘ κ) measurable_id hf

theorem channelCapacity_map_le {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) [IsMarkovKernel κ] {f : β → γ} (hf : Measurable f) :
    channelCapacity (κ.map f) ≤ channelCapacity κ := by
  rw [channelCapacity_le_iff]
  intro p _
  exact (channelMutualInfo_map_le p κ hf).trans (channelMutualInfo_le_channelCapacity κ p)

/-- **Equivalence between MI-DP and conditional channel capacity (Eq. `eq:capacity`)**:
$\mathcal{I}(M) = \sup_{i, u} \mathsf{C}(W_{(i, u)})$. -/
theorem miDPValue_eq_iSup_channelCapacity {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace α] [Nonempty α] {N : ℕ} (M : Kernel (Fin N → α) Ω) :
    miDPValue M = ⨆ (i : Fin N) (u : {k : Fin N // k ≠ i} → α),
      channelCapacity (recordChannel M i u) := by
  refine le_antisymm ?_ ?_
  · rw [miDPValue_le_iff]
    intro P_X hPX i
    rw [condMutualInfo_def]
    let P_split := P_X.map (splitCoord i)
    have hfst : IsProbabilityMeasure P_split.fst := inferInstance
    have hbound : ∀ u, channelMutualInfo (P_split.condKernel u) (recordChannel M i u) ≤
        ⨆ (j : Fin N) (v : {k : Fin N // k ≠ j} → α),
          channelCapacity (recordChannel M j v) := fun u ↦
      (channelMutualInfo_le_channelCapacity (recordChannel M i u) (P_split.condKernel u)).trans
        (le_iSup_of_le i <| le_iSup (fun v ↦ channelCapacity (recordChannel M i v)) u)
    calc ∫⁻ u, channelMutualInfo (P_split.condKernel u) (recordChannel M i u) ∂P_split.fst
        ≤ ∫⁻ _, (⨆ (j : Fin N) (v : {k : Fin N // k ≠ j} → α),
            channelCapacity (recordChannel M j v)) ∂P_split.fst := lintegral_mono hbound
      _ = ⨆ (j : Fin N) (v : {k : Fin N // k ≠ j} → α),
            channelCapacity (recordChannel M j v) := by
          rw [lintegral_const, measure_univ, mul_one]
  · refine iSup_le fun i ↦ iSup_le fun u ↦ ?_
    rw [channelCapacity_le_iff]
    intro p _
    let P_X : Measure (Fin N → α) := ((Measure.dirac u).prod p).map (splitCoord i).symm
    have hPX : IsProbabilityMeasure P_X := inferInstance
    have hsplit : P_X.map (splitCoord i) = (Measure.dirac u).prod p := by
      dsimp only [P_X]
      rw [Measure.map_map (splitCoord i).measurable (splitCoord i).symm.measurable]; simp
    have hfst : ((Measure.dirac u).prod p).fst = Measure.dirac u := Measure.fst_prod
    have hcond : ((Measure.dirac u).prod p).condKernel =ᵐ[Measure.dirac u] Kernel.const _ p := by
      simpa [Measure.compProd_const] using
        ProbabilityTheory.condKernel_compProd (Measure.dirac u) (Kernel.const _ p)
    have hcond_u : ((Measure.dirac u).prod p).condKernel u = p := by
      by_contra hne
      have h0 := ae_iff.mp hcond
      rw [Measure.dirac_apply_of_mem (a := u) hne] at h0; exact one_ne_zero h0
    have hcongr_ck : ∀ v, (P_X.map (splitCoord i)).condKernel v =
        ((Measure.dirac u).prod p).condKernel v := by
      have hgen : ∀ (μ₁ μ₂ : Measure (({k : Fin N // k ≠ i} → α) × α))
          [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
          μ₁ = μ₂ → ∀ v, μ₁.condKernel v = μ₂.condKernel v := fun _ _ _ _ h v ↦ by subst h; rfl
      exact hgen _ _ hsplit
    have hfst_map : (P_X.map (splitCoord i)).fst = Measure.dirac u := by
      change Measure.map Prod.fst (P_X.map (splitCoord i)) = Measure.dirac u
      rw [hsplit]; exact hfst
    have hcmi : condMutualInfo P_X M i = channelMutualInfo p (recordChannel M i u) := by
      rw [condMutualInfo_def]; dsimp only; simp_rw [hcongr_ck]
      rw [hfst_map, lintegral_dirac, hcond_u]
    rw [← hcmi]; exact condMutualInfo_le_miDPValue M P_X i

/-- **Channel-capacity characterization of MI-DP**. -/
theorem isMIDP_iff_forall_channelCapacity_le {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [StandardBorelSpace α] [Nonempty α] {N : ℕ} (M : Kernel (Fin N → α) Ω) (κ : ℝ) :
    IsMIDP M κ ↔
      ∀ (i : Fin N) (u : {k : Fin N // k ≠ i} → α),
        channelCapacity (recordChannel M i u) ≤ ENNReal.ofReal κ := by
  rw [isMIDP_iff, ← miDPValue_le_iff, miDPValue_eq_iSup_channelCapacity]; simp only [iSup_le_iff]

end ChannelCapacityAndMIDP

/-! ### 2. Binary channel cap, symmetric Gaussian channels, and exact reduction -/

section BinaryUniversalAndGaussian

/-- **Universal binary channel mutual-information cap**: $I(\pi, W) \le \log 2$ for every Markov
kernel $W : \mathrm{Bool} \leadsto \Omega$. -/
theorem channelMutualInfo_bool_le_log_two {Ω : Type*} [MeasurableSpace Ω]
    (p : Measure Bool) [IsProbabilityMeasure p] (W : Kernel Bool Ω) [IsMarkovKernel W] :
    channelMutualInfo p W ≤ ENNReal.ofReal (Real.log 2) := by
  calc channelMutualInfo p W
      = channelMutualInfo p (W ∘ₖ Kernel.id) := by rw [Kernel.comp_id]
    _ ≤ channelMutualInfo p Kernel.id := channelMutualInfo_comp_le p Kernel.id W
    _ ≤ channelMutualInfo uniformBoolMeasure Kernel.id :=
        channelMutualInfo_id_le_uniformBoolMeasure p
    _ = ENNReal.ofReal (Real.log 2) := channelMutualInfo_uniformBoolMeasure_id

/-- **Universal binary channel capacity bound**: $\mathsf{C}(W) \le \log 2$. -/
theorem channelCapacity_bool_le_log_two {Ω : Type*} [MeasurableSpace Ω]
    (W : Kernel Bool Ω) [IsMarkovKernel W] :
    channelCapacity W ≤ ENNReal.ofReal (Real.log 2) := by
  rw [channelCapacity_le_iff]; intro p _; exact channelMutualInfo_bool_le_log_two p W

/-- Symmetric Gaussian binary channel mapping `false ↦ N(m₀, S)` and `true ↦ N(m₁, S)`. -/
@[expose] noncomputable def gaussianBinaryChannel {d : ℕ}
    (m₀ m₁ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    Kernel Bool (EuclideanSpace ℝ (Fin d)) :=
  Kernel.boolKernel (multivariateGaussian m₀ S) (multivariateGaussian m₁ S)

lemma gaussianBinaryChannel_def {d : ℕ}
    (m₀ m₁ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    gaussianBinaryChannel m₀ m₁ S =
      Kernel.boolKernel (multivariateGaussian m₀ S) (multivariateGaussian m₁ S) := rfl

@[simp, grind =] lemma gaussianBinaryChannel_apply {d : ℕ}
    (m₀ m₁ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) (b : Bool) :
    gaussianBinaryChannel m₀ m₁ S b =
      if b then multivariateGaussian m₁ S else multivariateGaussian m₀ S := rfl

lemma gaussianBinaryChannel_false {d : ℕ}
    (m₀ m₁ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    gaussianBinaryChannel m₀ m₁ S false = multivariateGaussian m₀ S := rfl

lemma gaussianBinaryChannel_true {d : ℕ}
    (m₀ m₁ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    gaussianBinaryChannel m₀ m₁ S true = multivariateGaussian m₁ S := rfl

instance instIsMarkovKernel_gaussianBinaryChannel {d : ℕ}
    (m₀ m₁ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) :
    IsMarkovKernel (gaussianBinaryChannel m₀ m₁ S) where
  isProbabilityMeasure b := by
    cases b <;> dsimp [gaussianBinaryChannel, Kernel.boolKernel] <;> infer_instance

/-- Canonical scalar symmetric Gaussian binary channel $b \mapsto \mathcal{N}(\pm\sqrt{q}/2, 1)$. -/
@[expose] noncomputable def gaussianBinaryChannel1D (q : ℝ) : Kernel Bool ℝ :=
  Kernel.boolKernel (gaussianReal (-Real.sqrt q / 2) 1) (gaussianReal (Real.sqrt q / 2) 1)

lemma gaussianBinaryChannel1D_def (q : ℝ) :
    gaussianBinaryChannel1D q =
      Kernel.boolKernel (gaussianReal (-Real.sqrt q / 2) 1) (gaussianReal (Real.sqrt q / 2) 1) :=
  rfl

@[simp, grind =] lemma gaussianBinaryChannel1D_apply (q : ℝ) (b : Bool) :
    gaussianBinaryChannel1D q b =
      if b then gaussianReal (Real.sqrt q / 2) 1 else gaussianReal (-Real.sqrt q / 2) 1 := rfl

lemma gaussianBinaryChannel1D_false (q : ℝ) :
    gaussianBinaryChannel1D q false = gaussianReal (-Real.sqrt q / 2) 1 := rfl

lemma gaussianBinaryChannel1D_true (q : ℝ) :
    gaussianBinaryChannel1D q true = gaussianReal (Real.sqrt q / 2) 1 := rfl

instance instIsMarkovKernel_gaussianBinaryChannel1D (q : ℝ) :
    IsMarkovKernel (gaussianBinaryChannel1D q) where
  isProbabilityMeasure b := by
    cases b <;> dsimp [gaussianBinaryChannel1D, Kernel.boolKernel] <;> infer_instance

/-- Binary Gaussian channel capacity function
$\psi(q) = \log 2 - \mathbb{E}_{Z \sim \mathcal{N}(0, 1)}[\log(1 + e^{-q/2 - \sqrt{q}\,Z})]$
(Eq. `eq:binarycapacity`). -/
@[expose] noncomputable def binaryCapacityReal (q : ℝ) : ℝ :=
  Real.log 2 - ∫ z : ℝ, Real.log (1 + Real.exp (-q / 2 - Real.sqrt q * z)) ∂gaussianReal 0 1

lemma binaryCapacityReal_def (q : ℝ) :
    binaryCapacityReal q =
      Real.log 2 - ∫ z : ℝ, Real.log (1 + Real.exp (-q / 2 - Real.sqrt q * z)) ∂gaussianReal 0 1 :=
  rfl

/-- Extended Mahalanobis quadratic form $q_S(s)$: equals $s^{\mathsf{T}} S^\dagger s$ when
$s \in \mathrm{range}(S)$, and $+\infty$ otherwise. -/
@[expose] noncomputable def extendedMahalanobis {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := by
  classical
  exact if s ∈ LinearMap.range S.toEuclideanLin then
    ENNReal.ofReal ⟪s, S.covariancePseudoInverse.toEuclideanLin s⟫
  else ⊤

lemma extendedMahalanobis_def {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    extendedMahalanobis S s = by
      classical
      exact if s ∈ LinearMap.range S.toEuclideanLin then
        ENNReal.ofReal ⟪s, S.covariancePseudoInverse.toEuclideanLin s⟫
      else ⊤ := rfl

@[simp, grind =] lemma extendedMahalanobis_of_mem_range {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) {s : EuclideanSpace ℝ (Fin d)}
    (hs : s ∈ LinearMap.range S.toEuclideanLin) :
    extendedMahalanobis S s = ENNReal.ofReal ⟪s, S.covariancePseudoInverse.toEuclideanLin s⟫ := by
  classical simp [extendedMahalanobis_def, hs]

@[simp, grind =] lemma extendedMahalanobis_of_not_mem_range {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) {s : EuclideanSpace ℝ (Fin d)}
    (hs : s ∉ LinearMap.range S.toEuclideanLin) :
    extendedMahalanobis S s = ⊤ := by
  classical simp [extendedMahalanobis_def, hs]

lemma extendedMahalanobis_zero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    extendedMahalanobis S 0 = 0 := by
  rw [extendedMahalanobis_of_mem_range S (Submodule.zero_mem _)]; simp

lemma extendedMahalanobis_neg {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    extendedMahalanobis S (-s) = extendedMahalanobis S s := by
  by_cases hs : s ∈ LinearMap.range S.toEuclideanLin
  · rw [extendedMahalanobis_of_mem_range S hs,
      extendedMahalanobis_of_mem_range S ((Submodule.neg_mem_iff _).mpr hs)]; simp
  · rw [extendedMahalanobis_of_not_mem_range S hs,
      extendedMahalanobis_of_not_mem_range S (by rwa [Submodule.neg_mem_iff])]

lemma extendedMahalanobis_of_posDef {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (s : EuclideanSpace ℝ (Fin d)) :
    extendedMahalanobis S s = ENNReal.ofReal ⟪s, S⁻¹.toEuclideanLin s⟫ := by
  have hs : s ∈ LinearMap.range S.toEuclideanLin := by
    refine ⟨S⁻¹.toEuclideanLin s, ?_⟩
    have hm : S * S⁻¹ = 1 :=
      Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)
    have happly := DFunLike.congr_fun (Matrix.toLpLin_mul_same (p := 2) S S⁻¹) s
    rw [hm] at happly; simpa [Matrix.toEuclideanLin] using happly.symm
  rw [extendedMahalanobis_of_mem_range S hs, Matrix.covariancePseudoInverse_of_posDef hS]

/-- Extended binary Gaussian capacity $\psi_{\mathrm{ext}} : [0, \infty] \to [0, \log 2]$. -/
@[expose] noncomputable def psiExt (q : ℝ≥0∞) : ℝ≥0∞ :=
  if q = ⊤ then ENNReal.ofReal (Real.log 2) else ENNReal.ofReal (binaryCapacityReal q.toReal)

lemma psiExt_def (q : ℝ≥0∞) :
    psiExt q =
      if q = ⊤ then ENNReal.ofReal (Real.log 2) else ENNReal.ofReal (binaryCapacityReal q.toReal) :=
  rfl

@[simp, grind =] lemma psiExt_top : psiExt ⊤ = ENNReal.ofReal (Real.log 2) := by simp [psiExt_def]

@[simp, grind =] lemma psiExt_ofReal {q : ℝ} (hq : 0 ≤ q) :
    psiExt (ENNReal.ofReal q) = ENNReal.ofReal (binaryCapacityReal q) := by
  simp [psiExt_def, ENNReal.toReal_ofReal hq]

/-! #### Evaluating the 1D symmetric Gaussian binary channel capacity -/

private lemma map_neg_gaussianBinaryChannel1D (q : ℝ) (b : Bool) :
    (gaussianBinaryChannel1D q b).map Neg.neg = gaussianBinaryChannel1D q (!b) := by
  cases b <;> simp [gaussianReal_map_neg] <;> congr 1 <;> ring

private lemma compProd_map_not_neg (μ : Measure Bool) [IsProbabilityMeasure μ] (q : ℝ) :
    (μ ⊗ₘ gaussianBinaryChannel1D q).map (Prod.map Bool.not Neg.neg) =
      μ.map Bool.not ⊗ₘ gaussianBinaryChannel1D q := by
  let W := gaussianBinaryChannel1D q
  have hnot : Measurable Bool.not := fun _ _ ↦ trivial
  refine (Measure.ext_prod fun {s} {t} hs ht ↦ ?_).symm
  rw [Measure.compProd_apply_prod hs ht,
    Measure.map_apply (hnot.prodMap measurable_neg) (hs.prod ht)]
  have hpre : Prod.map Bool.not Neg.neg ⁻¹' (s ×ˢ t) =
      (Bool.not ⁻¹' s) ×ˢ (Neg.neg ⁻¹' t) := by ext ⟨b, y⟩; simp
  rw [hpre, Measure.compProd_apply_prod (hnot hs) (measurable_neg ht),
    ← lintegral_indicator hs, ← lintegral_indicator (hnot hs)]
  have hfun : (fun b ↦ (Bool.not ⁻¹' s).indicator (fun a ↦ W a (Neg.neg ⁻¹' t)) b) =
      fun b ↦ s.indicator (fun a ↦ W a t) (!b) := by
    ext b; by_cases hb : (!b) ∈ s
    · simp only [Set.mem_preimage, hb, Set.indicator_of_mem]
      rw [← Measure.map_apply measurable_neg ht, map_neg_gaussianBinaryChannel1D]
    · simp [Set.mem_preimage, hb]
  rw [hfun, lintegral_map (f := fun a ↦ s.indicator (fun x ↦ W x t) a) _ hnot]
  exact Measurable.indicator (Kernel.measurable_coe W ht) hs

private lemma channelMutualInfo_map_not_eq (μ : Measure Bool) [IsProbabilityMeasure μ] (q : ℝ) :
    channelMutualInfo (μ.map Bool.not) (gaussianBinaryChannel1D q) =
      channelMutualInfo μ (gaussianBinaryChannel1D q) := by
  have hnot : Measurable Bool.not := fun _ _ ↦ trivial
  have hle : ∀ ν : Measure Bool, IsProbabilityMeasure ν →
      channelMutualInfo (ν.map Bool.not) (gaussianBinaryChannel1D q) ≤
        channelMutualInfo ν (gaussianBinaryChannel1D q) := fun ν _ ↦ by
    rw [channelMutualInfo_def, channelMutualInfo_def, ← compProd_map_not_neg ν q]
    exact mutualInfo_map_prodMap_le (ν ⊗ₘ gaussianBinaryChannel1D q) hnot measurable_neg
  refine le_antisymm (hle μ inferInstance) ?_
  have hinv : (μ.map Bool.not).map Bool.not = μ := by
    rw [Measure.map_map hnot hnot]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (hnot.comp hnot) hs]; congr 1; ext b; cases b <;> rfl
  have h2 := hle (μ.map Bool.not) inferInstance
  rwa [hinv] at h2

private lemma half_smul_add_map_not_eq_uniformBoolMeasure (μ : Measure Bool)
    [IsProbabilityMeasure μ] :
    ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • μ + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • μ.map Bool.not = uniformBoolMeasure := by
  have hnot : Measurable Bool.not := fun _ _ ↦ trivial
  have hsum_prob : μ {true} + μ {false} = 1 := by
    have hu : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
    rw [← measure_union (by simp) (measurableSet_singleton false), ← hu, measure_univ]
  have hpair : ∀ b : Bool, (μ {b} + μ {!b}) = 1 := fun b ↦ by
    cases b <;> simpa [add_comm] using hsum_prob
  refine Measure.ext_of_singleton fun b ↦ ?_
  have hmap_sing : (μ.map Bool.not) {b} = μ {!b} := by
    rw [Measure.map_apply hnot (measurableSet_singleton b)]
    congr 1; ext x; cases x <;> cases b <;> simp
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    hmap_sing, uniformBoolMeasure_singleton, ← mul_add, hpair b, mul_one]
  norm_num

/-- For every `q : ℝ`, `uniformBoolMeasure` achieves capacity on `gaussianBinaryChannel1D q`. -/
lemma channelCapacity_gaussianBinaryChannel1D_eq_uniform (q : ℝ) :
    channelCapacity (gaussianBinaryChannel1D q) =
      channelMutualInfo uniformBoolMeasure (gaussianBinaryChannel1D q) := by
  refine le_antisymm ?_ (channelMutualInfo_le_channelCapacity _ _)
  rw [channelCapacity_le_iff]; intro μ _
  have hnot : Measurable Bool.not := fun _ _ ↦ trivial
  have hnot_prob : IsProbabilityMeasure (μ.map Bool.not) :=
    ⟨by rw [Measure.map_apply hnot MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hconc := le_channelMutualInfo_smul_add_smul μ (μ.map Bool.not)
    (gaussianBinaryChannel1D q) (a := (2⁻¹ : ℝ≥0)) (b := (2⁻¹ : ℝ≥0)) (by norm_num)
  rw [channelMutualInfo_map_not_eq μ q, half_smul_add_map_not_eq_uniformBoolMeasure μ,
    ← add_mul] at hconc
  have hhalf : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add]; norm_num
  rw [hhalf, one_mul] at hconc; exact hconc

private lemma integrable_log_one_add_exp_affine (a b : ℝ) :
    Integrable (fun z : ℝ ↦ Real.log (1 + Real.exp (a + b * z))) (gaussianReal 0 1) := by
  have hint : Integrable (fun z : ℝ ↦ Real.log 2 + |a| + |b| * |z|) (gaussianReal 0 1) :=
    (integrable_const (Real.log 2 + |a|)).add ((integrable_abs_gaussianReal 0 1).const_mul |b|)
  have hm_log : Measurable (fun z : ℝ ↦ Real.log (1 + Real.exp (a + b * z))) := by fun_prop
  refine hint.mono' hm_log.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hpos : 0 ≤ Real.log (1 + Real.exp (a + b * z)) :=
    Real.log_nonneg (by linarith [Real.exp_pos (a + b * z)])
  rw [Real.norm_of_nonneg hpos]
  have hsum : 1 + Real.exp (a + b * z) ≤ 2 * Real.exp (max 0 (a + b * z)) := by
    linarith [Real.one_le_exp (le_max_left 0 (a + b * z)),
      Real.exp_le_exp.mpr (le_max_right 0 (a + b * z))]
  calc Real.log (1 + Real.exp (a + b * z))
      ≤ Real.log (2 * Real.exp (max 0 (a + b * z))) := Real.log_le_log (by positivity) hsum
    _ = Real.log 2 + max 0 (a + b * z) := by
        rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ Real.log 2 + |a + b * z| := by gcongr; exact max_le (abs_nonneg _) (le_abs_self _)
    _ ≤ Real.log 2 + (|a| + |b * z|) := by gcongr; exact abs_add_le a (b * z)
    _ = Real.log 2 + |a| + |b| * |z| := by rw [abs_mul]; ring

private lemma gaussianPDFReal_div_gaussianPDFReal (s y : ℝ) :
    gaussianPDFReal (-s / 2) 1 y / gaussianPDFReal (s / 2) 1 y = Real.exp (-s * y) := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  have hc : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hc, ← Real.exp_sub]; congr 1; simp only [NNReal.coe_one, mul_one]; ring

private lemma klDiv_gaussianBinaryChannel1D_true_eq {q : ℝ} (hq : 0 ≤ q) :
    klDiv (gaussianReal (Real.sqrt q / 2) 1)
      ((gaussianBinaryChannel1D q) ∘ₘ uniformBoolMeasure) =
      ENNReal.ofReal (binaryCapacityReal q) := by
  set s := Real.sqrt q
  have hwd_pdf : ∀ m : ℝ,
      gaussianReal m 1 = volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal m 1 y)) :=
    fun m ↦ gaussianReal_of_var_ne_zero m one_ne_zero
  set P₀ := gaussianReal (-s / 2) 1
  set P₁ := gaussianReal (s / 2) 1
  set M := (gaussianBinaryChannel1D q) ∘ₘ uniformBoolMeasure
  have hs_sq : s ^ 2 = q := Real.sq_sqrt hq
  have hM_eq : M = ((2⁻¹ : ℝ≥0∞) • P₀) + ((2⁻¹ : ℝ≥0∞) • P₁) := by
    dsimp only [M, gaussianBinaryChannel1D, P₀, P₁]
    rw [boolKernel_comp_measure, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
      add_comm]
  have hP₁_ac_M : P₁ ≪ M := hM_eq ▸ (Measure.absolutelyContinuous_smul (by norm_num)).trans
    (Measure.absolutelyContinuous_of_le fun _ ↦ le_add_left le_rfl)
  let p_mix : ℝ → ℝ := fun y ↦
    2⁻¹ * gaussianPDFReal (-s / 2) 1 y + 2⁻¹ * gaussianPDFReal (s / 2) 1 y
  have hM_wd : M = volume.withDensity (fun y ↦ ENNReal.ofReal (p_mix y)) := by
    rw [hM_eq, show P₀ = gaussianReal (-s / 2) 1 from rfl,
      show P₁ = gaussianReal (s / 2) 1 from rfl, hwd_pdf (-s / 2), hwd_pdf (s / 2),
      ← withDensity_smul (2⁻¹ : ℝ≥0∞) (by fun_prop),
      ← withDensity_smul (2⁻¹ : ℝ≥0∞) (by fun_prop), ← withDensity_add_left (by fun_prop)]
    congr 1; ext y
    have hp0 := gaussianPDFReal_nonneg (-s / 2) 1 y
    have hp1 := gaussianPDFReal_nonneg (s / 2) 1 y
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p_mix, h2]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hp0) (mul_nonneg (by norm_num) hp1)]
  have hP₁_wd : P₁ = volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal (s / 2) 1 y)) :=
    hwd_pdf (s / 2)
  have hP₁_ac_vol : P₁ ≪ volume := hP₁_wd ▸ withDensity_absolutelyContinuous _ _
  have hM_ac_vol : M ≪ volume := hM_wd ▸ withDensity_absolutelyContinuous _ _
  have hvol_ac_M : (volume : Measure ℝ) ≪ M := hM_wd ▸ absolutelyContinuous_withDensity_ofReal
    (((measurable_gaussianPDFReal _ _).const_mul _).add
      ((measurable_gaussianPDFReal _ _).const_mul _)).aemeasurable
    (ae_of_all _ fun y ↦ by
      dsimp only [p_mix]; linarith [gaussianPDFReal_pos (-s / 2) 1 y one_ne_zero,
        gaussianPDFReal_pos (s / 2) 1 y one_ne_zero])
  have hrn_M : M.rnDeriv volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (p_mix y) :=
    hM_wd ▸ volume.rnDeriv_withDensity (by fun_prop)
  have hrn_P₁ : P₁.rnDeriv volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (gaussianPDFReal (s / 2) 1 y) :=
    hP₁_wd ▸ volume.rnDeriv_withDensity (by fun_prop)
  have hdiv : P₁.rnDeriv M =ᵐ[volume] fun y ↦ P₁.rnDeriv volume y / M.rnDeriv volume y :=
    hvol_ac_M.ae_le (Measure.rnDeriv_eq_div hP₁_ac_vol hM_ac_vol)
  have hllr_P₁ : llr P₁ M =ᵐ[P₁] fun y ↦ Real.log 2 - Real.log (1 + Real.exp (-s * y)) := by
    refine hP₁_ac_vol.ae_le ?_
    filter_upwards [hdiv, hrn_P₁, hrn_M] with y hy h1 hM
    have hp1 : 0 < gaussianPDFReal (s / 2) 1 y := gaussianPDFReal_pos (s / 2) 1 y one_ne_zero
    have hmix_pos : 0 < p_mix y := by
      dsimp only [p_mix]; linarith [gaussianPDFReal_pos (-s / 2) 1 y one_ne_zero, hp1]
    rw [llr, hy, h1, hM, ENNReal.toReal_div, ENNReal.toReal_ofReal hp1.le,
      ENNReal.toReal_ofReal hmix_pos.le]
    have hfrac : gaussianPDFReal (s / 2) 1 y / p_mix y = 2 / (1 + Real.exp (-s * y)) := by
      dsimp only [p_mix]; rw [← gaussianPDFReal_div_gaussianPDFReal s y]; field_simp [hp1.ne']; ring
    rw [hfrac, Real.log_div two_ne_zero (by positivity)]
  have hmap_eq : P₁ = (gaussianReal 0 1).map (fun z ↦ s / 2 + z) := by
    dsimp only [P₁]
    simpa using (TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 (s / 2) 1).symm
  have hcomp : ((fun y ↦ Real.log 2 - Real.log (1 + Real.exp (-s * y))) ∘ fun z ↦ s / 2 + z) =
      fun z ↦ Real.log 2 - Real.log (1 + Real.exp (-q / 2 - s * z)) := by
    ext z; simp only [Function.comp_apply]; congr 2
    rw [show -s * (s / 2 + z) = -s ^ 2 / 2 - s * z by ring, hs_sq]
  have hf_meas : Measurable (fun y : ℝ ↦ Real.log 2 - Real.log (1 + Real.exp (-s * y))) := by
    fun_prop
  have hint_sub : Integrable (fun z : ℝ ↦ Real.log (1 + Real.exp (-q / 2 - s * z)))
      (gaussianReal 0 1) := by
    simpa only [sub_eq_add_neg, neg_mul] using integrable_log_one_add_exp_affine (-q / 2) (-s)
  have hint_P₁ : Integrable (fun y ↦ Real.log 2 - Real.log (1 + Real.exp (-s * y))) P₁ := by
    rw [hmap_eq, integrable_map_measure hf_meas.aestronglyMeasurable (by fun_prop), hcomp]
    exact (integrable_const _).sub hint_sub
  have hfin : klDiv P₁ M ≠ ∞ := klDiv_ne_top hP₁_ac_M ((integrable_congr hllr_P₁).mpr hint_P₁)
  have hkl_toReal : (klDiv P₁ M).toReal = binaryCapacityReal q := by
    rw [toReal_klDiv_of_measure_eq hP₁_ac_M (by simp), integral_congr_ae hllr_P₁,
      hmap_eq, integral_map (by fun_prop) hf_meas.aestronglyMeasurable]
    change (∫ z : ℝ, ((fun y ↦ Real.log 2 - Real.log (1 + Real.exp (-s * y))) ∘
      fun z ↦ s / 2 + z) z ∂gaussianReal 0 1) =
        Real.log 2 - ∫ z : ℝ, Real.log (1 + Real.exp (-q / 2 - s * z)) ∂gaussianReal 0 1
    rw [hcomp, integral_sub (integrable_const (Real.log 2)) hint_sub, integral_const,
      probReal_univ, one_smul]
  rw [← ENNReal.ofReal_toReal hfin, hkl_toReal]

private lemma klDiv_gaussianBinaryChannel1D_false_eq_true (q : ℝ) :
    klDiv (gaussianReal (-Real.sqrt q / 2) 1)
      ((gaussianBinaryChannel1D q) ∘ₘ uniformBoolMeasure) =
      klDiv (gaussianReal (Real.sqrt q / 2) 1)
        ((gaussianBinaryChannel1D q) ∘ₘ uniformBoolMeasure) := by
  set P₀ := gaussianReal (-Real.sqrt q / 2) 1
  set P₁ := gaussianReal (Real.sqrt q / 2) 1
  set M := (gaussianBinaryChannel1D q) ∘ₘ uniformBoolMeasure
  have hP₀_map : P₀.map Neg.neg = P₁ := by
    dsimp only [P₀, P₁]; rw [gaussianReal_map_neg]; congr 1; ring
  have hP₁_map : P₁.map Neg.neg = P₀ := by
    dsimp only [P₀, P₁]; rw [gaussianReal_map_neg]; congr 1; ring
  have hM_map : M.map Neg.neg = M := by
    have hM_eq : M = ((2⁻¹ : ℝ≥0∞) • P₀) + ((2⁻¹ : ℝ≥0∞) • P₁) := by
      dsimp only [M, gaussianBinaryChannel1D, P₀, P₁]
      rw [boolKernel_comp_measure, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
        add_comm]
    refine Measure.ext fun E hE ↦ ?_
    rw [Measure.map_apply measurable_neg hE, hM_eq]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [← Measure.map_apply measurable_neg hE, ← Measure.map_apply measurable_neg hE,
      hP₀_map, hP₁_map, add_comm]
  refine le_antisymm ?_ ?_
  · calc klDiv P₀ M = klDiv (P₁.map Neg.neg) (M.map Neg.neg) := by rw [hP₁_map, hM_map]
      _ ≤ klDiv P₁ M := klDiv_map_le P₁ M measurable_neg
  · calc klDiv P₁ M = klDiv (P₀.map Neg.neg) (M.map Neg.neg) := by rw [hP₀_map, hM_map]
      _ ≤ klDiv P₀ M := klDiv_map_le P₀ M measurable_neg

/-- **Capacity of the canonical 1D Gaussian binary channel (Eq. `eq:binarycapacity`)**. -/
theorem channelCapacity_gaussianBinaryChannel1D {q : ℝ} (hq : 0 ≤ q) :
    channelCapacity (gaussianBinaryChannel1D q) = ENNReal.ofReal (binaryCapacityReal q) := by
  rw [channelCapacity_gaussianBinaryChannel1D_eq_uniform, channelMutualInfo_eq_lintegral_klDiv,
    lintegral_fintype, Fintype.sum_bool]
  simp only [uniformBoolMeasure_singleton, gaussianBinaryChannel1D_true,
    gaussianBinaryChannel1D_false]
  rw [klDiv_gaussianBinaryChannel1D_false_eq_true q, ← add_mul, ← two_mul,
    mul_comm _ (2⁻¹ : ℝ≥0∞), ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
    klDiv_gaussianBinaryChannel1D_true_eq hq]

/-! #### Multivariate Gaussian binary channel reduction -/

private lemma toEuclideanLin_covariancePseudoInverse_apply_mem_range {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ LinearMap.range S.toEuclideanLin) :
    S.toEuclideanLin (S.covariancePseudoInverse.toEuclideanLin s) = s := by
  have hact := LinearMap.congr_fun (Matrix.toEuclideanLin_mul_covariancePseudoInverse hS) s
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe] at hact
  exact hact.trans (Submodule.starProjection_eq_self_iff.mpr hs)

private lemma inner_covariancePseudoInverse_eq_zero_iff {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ LinearMap.range S.toEuclideanLin) :
    ⟪s, S.covariancePseudoInverse.toEuclideanLin s⟫ = 0 ↔ s = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hSp := Matrix.posSemidef_covariancePseudoInverse S
  set R := CFC.sqrt S.covariancePseudoInverse
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S.covariancePseudoInverse)).isHermitian
  have hR_mul : R * R = S.covariancePseudoInverse :=
    CFC.sqrt_mul_sqrt_self S.covariancePseudoInverse hSp.nonneg
  have hsymm : R.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hR_herm
  have heq : R.toEuclideanLin (R.toEuclideanLin s) =
      S.covariancePseudoInverse.toEuclideanLin s := by
    rw [← hR_mul, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]; rfl
  have hR_norm : ‖R.toEuclideanLin s‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, hsymm s (R.toEuclideanLin s), heq]; exact h0
  have hRs0 : R.toEuclideanLin s = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hR_norm)
  have hSps0 : S.covariancePseudoInverse.toEuclideanLin s = 0 := by
    rw [← heq, hRs0, map_zero]
  rw [← toEuclideanLin_covariancePseudoInverse_apply_mem_range hS hs, hSps0, map_zero]

private lemma row_mul_matrix_mul_transpose_apply {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ((Matrix.of fun (_ : Fin 1) j ↦ v j) * B *
      (Matrix.of fun (_ : Fin 1) j ↦ v j).transpose) 0 0 = ⟪v, B.toEuclideanLin v⟫ := by
  have happly : (B.toEuclideanLin v).ofLp = B.mulVec v.ofLp :=
    Matrix.ofLp_toLpLin (p := 2) (q := 2) B v
  rw [EuclideanSpace.inner_eq_star_dotProduct, happly]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec,
    dotProduct, star_trivial, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

private lemma posSemidef_schur_rankOne {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ LinearMap.range S.toEuclideanLin)
    (hq : 0 < ⟪s, S.covariancePseudoInverse.toEuclideanLin s⟫) :
    (S - (⟪s, S.covariancePseudoInverse.toEuclideanLin s⟫)⁻¹ •
      Matrix.vecMulVec s.ofLp s.ofLp).PosSemidef := by
  let q : ℝ := ⟪s, S.covariancePseudoInverse.toEuclideanLin s⟫
  let R : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ s j
  let B : Matrix (Fin d) (Fin 1) ℝ := R.transpose
  let D : Matrix (Fin 1) (Fin 1) ℝ := q • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hD_pos : D.PosDef := (Matrix.PosDef.one (R := ℝ) (n := Fin 1)).smul hq
  have hS_pinv : S.hermitianPseudoInverse = S.covariancePseudoInverse :=
    (Matrix.eq_hermitianPseudoInverse_of_penrose hS.isHermitian
      (Matrix.mul_covariancePseudoInverse_mul hS) (Matrix.covariancePseudoInverse_mul_self_mul S)
      (Matrix.isHermitian_mul_covariancePseudoInverse S)
      (Matrix.isHermitian_covariancePseudoInverse_mul S)).symm
  have hker : (1 - S * S.hermitianPseudoInverse) * B = 0 := by
    rw [← Matrix.range_toEuclideanLin_le_iff_one_sub_mul_hermitianPseudoInverse_mul_eq_zero
      hS.isHermitian]
    rintro _ ⟨x, rfl⟩
    have hBx : B.toEuclideanLin x = x 0 • s := by
      ext i; simp [B, R, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      ring
    rw [hBx]; exact Submodule.smul_mem _ _ hs
  have hschur11 : (D - B.transpose * S.hermitianPseudoInverse * B).PosSemidef := by
    have heq0 : D - B.transpose * S.hermitianPseudoInverse * B = 0 := by
      rw [hS_pinv]
      ext i j; fin_cases i; fin_cases j
      change D 0 0 - (R * S.covariancePseudoInverse * R.transpose) 0 0 = 0
      rw [row_mul_matrix_mul_transpose_apply]; simp [D, q]
    rw [heq0]; exact Matrix.PosSemidef.zero
  have hblock : (Matrix.fromBlocks S B B.transpose D).PosSemidef :=
    Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁.mpr ⟨hS, hker, hschur11⟩
  have h22 := Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂.mp hblock |>.2.2
  have hD_pinv : D.hermitianPseudoInverse = q⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Matrix.hermitianPseudoInverse_of_posDef hD_pos]
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    change (D * (q⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    simp only [D, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul]
    rw [mul_one]
    exact inv_mul_cancel₀ hq.ne'
  have hrank1 : B * D.hermitianPseudoInverse * B.transpose =
      q⁻¹ • Matrix.vecMulVec s.ofLp s.ofLp := by
    rw [hD_pinv]
    ext i j; simp [B, R, Matrix.mul_apply, Matrix.vecMulVec_apply]; ring
  rwa [hrank1] at h22

private lemma map_inner_sub_multivariateGaussian {d : ℕ}
    (m₀ m : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (w : EuclideanSpace ℝ (Fin d)) :
    (multivariateGaussian m S).map (fun x ↦ ⟪w, x - m₀⟫) =
      gaussianReal ⟪w, m - m₀⟫ ⟪w, S.toEuclideanLin w⟫.toNNReal := by
  let L : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ w j
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ -⟪w, m₀⟫
  have hmean : ∀ x : EuclideanSpace ℝ (Fin d),
      (L.toEuclideanLin x + c) 0 = ⟪w, x - m₀⟫ := fun x ↦ by
    simp only [PiLp.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, L, Matrix.of_apply, inner_sub_right]
    have hdot : (∑ j : Fin d, w j * x j) = ⟪w, x⟫ := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]; rfl
    change (∑ j : Fin d, w j * x j) + (-⟪w, m₀⟫) = ⟪w, x⟫ - ⟪w, m₀⟫
    rw [hdot]; ring
  have hfac : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪w, x - m₀⟫) =
      (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) ∘
        (fun x : EuclideanSpace ℝ (Fin d) ↦ L.toEuclideanLin x + c) := by
    ext x; exact (hmean x).symm
  rw [hfac, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_affine_multivariateGaussian m hS L c]
  have heval := (measurePreserving_eval_multivariateGaussian
    (μ := L.toEuclideanLin m + c) (S := L * S * L.transpose)
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same L) (i := (0 : Fin 1))).map_eq
  rw [heval, hmean m, row_mul_matrix_mul_transpose_apply S w]

private lemma charFun_comp_measure_apply {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [OpensMeasurableSpace E]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α E) [IsMarkovKernel κ] (t : E) :
    charFun (κ ∘ₘ μ) t = ∫ a, charFun (κ a) t ∂μ := by
  rw [charFun_apply]
  have hcont : Continuous (fun x : E ↦ Complex.exp (⟪x, t⟫ * Complex.I)) := by fun_prop
  have hint : Integrable (fun x : E ↦ Complex.exp (⟪x, t⟫ * Complex.I)) (κ ∘ₘ μ) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simp [Complex.norm_exp_ofReal_mul_I])
  change ∫ x, Complex.exp (⟪x, t⟫ * Complex.I) ∂(μ.bind κ) = _
  rw [Measure.integral_bind κ.aemeasurable hint]; rfl

private lemma gaussianBinaryChannel_eq_map_and_comp {d : ℕ}
    (m₀ m₁ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (hs : m₁ - m₀ ∈ LinearMap.range S.toEuclideanLin)
    (hq : 0 < ⟪m₁ - m₀, S.covariancePseudoInverse.toEuclideanLin (m₁ - m₀)⟫) :
    let q := ⟪m₁ - m₀, S.covariancePseudoInverse.toEuclideanLin (m₁ - m₀)⟫
    (∃ T : EuclideanSpace ℝ (Fin d) → ℝ, Measurable T ∧
      (gaussianBinaryChannel m₀ m₁ S).map T = gaussianBinaryChannel1D q) ∧
    (∃ κ_rev : Kernel ℝ (EuclideanSpace ℝ (Fin d)), IsMarkovKernel κ_rev ∧
      κ_rev ∘ₖ gaussianBinaryChannel1D q = gaussianBinaryChannel m₀ m₁ S) := by
  intro q
  set s := m₁ - m₀
  let m_mid : EuclideanSpace ℝ (Fin d) := (2⁻¹ : ℝ) • (m₀ + m₁)
  have hm0 : m₀ = m_mid - (2⁻¹ : ℝ) • s := by dsimp only [m_mid, s]; module
  have hm1 : m₁ = m_mid + (2⁻¹ : ℝ) • s := by dsimp only [m_mid, s]; module
  let u := S.covariancePseudoInverse.toEuclideanLin s
  have hSu : S.toEuclideanLin u = s := toEuclideanLin_covariancePseudoInverse_apply_mem_range hS hs
  have hus : ⟪u, s⟫ = q := real_inner_comm _ _
  have huSu : ⟪u, S.toEuclideanLin u⟫ = q := by rw [hSu, hus]
  let sqq := Real.sqrt q
  have hsqq_pos : 0 < sqq := Real.sqrt_pos.mpr hq
  have hsqq_sq : sqq ^ 2 = q := Real.sq_sqrt hq.le
  constructor
  · let w := sqq⁻¹ • u
    let T : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪w, x - m_mid⟫
    have hT_meas : Measurable T :=
      (continuous_const.inner (continuous_id.sub continuous_const)).measurable
    refine ⟨T, hT_meas, ?_⟩
    have hwSw : ⟪w, S.toEuclideanLin w⟫ = 1 := by
      simp only [w, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, huSu]
      rw [← mul_assoc, ← sq, inv_pow, hsqq_sq, inv_mul_cancel₀ hq.ne']
    ext b : 1; rw [Kernel.map_apply _ hT_meas]; cases b
    · rw [gaussianBinaryChannel_false, gaussianBinaryChannel1D_false,
        map_inner_sub_multivariateGaussian m_mid m₀ hS w, hwSw, Real.toNNReal_one, hm0]
      congr 1
      rw [show m_mid - (2⁻¹ : ℝ) • s - m_mid = -((2⁻¹ : ℝ) • s) by abel,
        inner_neg_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hus]
      calc -(sqq⁻¹ * (2⁻¹ * q)) = -(sqq⁻¹ * sqq ^ 2) / 2 := by rw [hsqq_sq]; ring
        _ = -sqq / 2 := by field_simp [hsqq_pos.ne']
    · rw [gaussianBinaryChannel_true, gaussianBinaryChannel1D_true,
        map_inner_sub_multivariateGaussian m_mid m₁ hS w, hwSw, Real.toNNReal_one, hm1]
      congr 1
      rw [add_sub_cancel_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hus]
      calc sqq⁻¹ * (2⁻¹ * q) = (sqq⁻¹ * sqq ^ 2) / 2 := by rw [hsqq_sq]; ring
        _ = sqq / 2 := by field_simp [hsqq_pos.ne']
  · let S_res : Matrix (Fin d) (Fin d) ℝ := S - q⁻¹ • Matrix.vecMulVec s.ofLp s.ofLp
    have hS_res : S_res.PosSemidef := posSemidef_schur_rankOne hS hs hq
    let meanY : ℝ → EuclideanSpace ℝ (Fin d) := fun y ↦ m_mid + (y / sqq) • s
    let κ_rev : Kernel ℝ (EuclideanSpace ℝ (Fin d)) :=
      Kernel.mk (fun y ↦ multivariateGaussian (meanY y) S_res)
        (measurable_multivariateGaussian.comp
          ((continuous_const.add
            ((continuous_id.div_const sqq).smul continuous_const)).measurable.prodMk
            measurable_const))
    have hκ_rev_markov : IsMarkovKernel κ_rev :=
      ⟨fun y ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian (meanY y) S_res))⟩
    refine ⟨κ_rev, hκ_rev_markov, ?_⟩
    ext b : 1; rw [Kernel.comp_apply]; refine Measure.ext_of_charFun ?_; ext t
    rw [charFun_comp_measure_apply]
    have h_inner : ∀ y : ℝ,
        charFun (κ_rev y) t =
          Complex.exp (↑⟪t, m_mid⟫ * Complex.I - ↑(t.ofLp ⬝ᵥ S_res.mulVec t.ofLp) / 2) *
            Complex.exp (↑(⟪t, s⟫ / sqq) * ↑y * Complex.I) := fun y ↦ by
      change charFun (multivariateGaussian (meanY y) S_res) t = _
      rw [charFun_multivariateGaussian hS_res t, ← Complex.exp_add]; congr 1
      simp only [meanY, inner_add_right, inner_smul_right, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_div]; ring
    simp_rw [h_inner, integral_const_mul, ← charFun_apply_real]
    have hquad_res : t.ofLp ⬝ᵥ S_res.mulVec t.ofLp =
        t.ofLp ⬝ᵥ S.mulVec t.ofLp - q⁻¹ * ⟪t, s⟫ ^ 2 := by
      have hts : ⟪t, s⟫ = ∑ i : Fin d, t i * s i := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
      simp only [S_res, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, dotProduct, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum, hts, sq, Finset.sum_mul]
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]; simp only [mul_assoc, mul_left_comm, mul_comm]
    have hsq_c : (↑sqq : ℂ) ^ 2 = ↑q := by rw [← Complex.ofReal_pow, hsqq_sq]
    have hsqrt_c : (Real.sqrt q : ℂ) = ↑sqq := rfl
    have hsq_ne : (↑sqq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqq_pos.ne'
    have hq_ne : (↑q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    cases b
    · rw [gaussianBinaryChannel1D_false, gaussianBinaryChannel_false, charFun_gaussianReal,
        charFun_multivariateGaussian hS t, ← Complex.exp_add]; congr 1; rw [hm0, hquad_res]
      simp only [inner_sub_right, inner_smul_right, NNReal.coe_one, Complex.ofReal_one, one_mul,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat, hsqrt_c]
      field_simp [hsq_ne, hq_ne]; rw [hsq_c]; ring
    · rw [gaussianBinaryChannel1D_true, gaussianBinaryChannel_true, charFun_gaussianReal,
        charFun_multivariateGaussian hS t, ← Complex.exp_add]; congr 1; rw [hm1, hquad_res]
      simp only [inner_add_right, inner_smul_right, NNReal.coe_one, Complex.ofReal_one, one_mul,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, hsqrt_c]
      field_simp [hsq_ne, hq_ne]; rw [hsq_c]; ring

private lemma channelCapacity_gaussianBinaryChannel_of_not_mem_range {d : ℕ}
    (m₀ m₁ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (hs : m₁ - m₀ ∉ LinearMap.range S.toEuclideanLin) :
    channelCapacity (gaussianBinaryChannel m₀ m₁ S) = ENNReal.ofReal (Real.log 2) := by
  refine le_antisymm (channelCapacity_bool_le_log_two _) ?_
  let s := m₁ - m₀
  let R := LinearMap.range S.toEuclideanLin
  let v := Rᗮ.starProjection s
  have hv_eq : v = s - R.starProjection s := Submodule.starProjection_orthogonal_val s
  have hv_mem : v ∈ Rᗮ := by rw [hv_eq]; exact Submodule.sub_starProjection_mem_orthogonal s
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    rw [hv0, eq_comm, sub_eq_zero] at hv_eq
    exact hs (Submodule.starProjection_eq_self_iff.mp hv_eq.symm)
  have hvs : ⟪v, s⟫ = ‖v‖ ^ 2 := by
    have hperp : ⟪v, R.starProjection s⟫ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal R v).mp hv_mem _ (by simp)
    calc ⟪v, s⟫ = ⟪v, v + R.starProjection s⟫ := by rw [hv_eq]; abel_nf
      _ = ⟪v, v⟫ + ⟪v, R.starProjection s⟫ := inner_add_right _ _ _
      _ = ‖v‖ ^ 2 := by rw [real_inner_self_eq_norm_sq, hperp, add_zero]
  have hvs_ne : ⟪v, s⟫ ≠ 0 := hvs ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
  have hSv0 : S.toEuclideanLin v = 0 := by
    have hortho : ∀ x : EuclideanSpace ℝ (Fin d), ⟪x, S.toEuclideanLin v⟫ = 0 := fun x ↦ by
      have hsymm : S.toEuclideanLin.IsSymmetric :=
        Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
      rw [← hsymm x v]; exact (Submodule.mem_orthogonal R v).mp hv_mem _ ⟨x, rfl⟩
    have h0 := hortho (S.toEuclideanLin v)
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
  let dec : ℝ → Bool := fun r ↦ if r = ⟪v, s⟫ then true else false
  let proj : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪v, x - m₀⟫
  have hdec_meas : Measurable dec :=
    Measurable.ite (measurableSet_singleton ⟪v, s⟫) measurable_const measurable_const
  have hproj_meas : Measurable proj :=
    (continuous_const.inner (continuous_id.sub continuous_const)).measurable
  have hT_meas : Measurable (dec ∘ proj) := hdec_meas.comp hproj_meas
  have hT_map : (gaussianBinaryChannel m₀ m₁ S).map (dec ∘ proj) = Kernel.id := by
    ext b : 1
    rw [Kernel.map_apply _ hT_meas, ← Measure.map_map hdec_meas hproj_meas]
    have hproj : ∀ m : EuclideanSpace ℝ (Fin d),
        (multivariateGaussian m S).map proj = Measure.dirac ⟪v, m - m₀⟫ := fun m ↦ by
      dsimp only [proj]
      rw [map_inner_sub_multivariateGaussian m₀ m hS v, hSv0, inner_zero_right,
        Real.toNNReal_zero, gaussianReal_zero_var]
    cases b
    · rw [gaussianBinaryChannel_false, hproj m₀, sub_self, inner_zero_right,
        Measure.map_dirac, Kernel.id_apply]; simp [dec, Ne.symm hvs_ne]
    · rw [gaussianBinaryChannel_true, hproj m₁, show m₁ - m₀ = s from rfl,
        Measure.map_dirac, Kernel.id_apply]; simp [dec]
  calc ENNReal.ofReal (Real.log 2)
      = channelMutualInfo uniformBoolMeasure (Kernel.id : Kernel Bool Bool) :=
        channelMutualInfo_uniformBoolMeasure_id.symm
    _ ≤ channelCapacity (Kernel.id : Kernel Bool Bool) := channelMutualInfo_le_channelCapacity _ _
    _ = channelCapacity ((gaussianBinaryChannel m₀ m₁ S).map (dec ∘ proj)) := by rw [hT_map]
    _ ≤ channelCapacity (gaussianBinaryChannel m₀ m₁ S) :=
        channelCapacity_map_le (gaussianBinaryChannel m₀ m₁ S) hT_meas

/-- **Exact capacity of a multivariate Gaussian binary channel**: for any `S.PosSemidef`,
$\mathsf{C}(\mathrm{Bool} \mapsto \mathcal{N}(m_b, S)) = \psi_{\mathrm{ext}}(q_S(m_1 - m_0))$. -/
theorem channelCapacity_gaussianBinaryChannel {d : ℕ}
    (m₀ m₁ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    channelCapacity (gaussianBinaryChannel m₀ m₁ S) =
      psiExt (extendedMahalanobis S (m₁ - m₀)) := by
  by_cases hs : m₁ - m₀ ∈ LinearMap.range S.toEuclideanLin
  · rw [extendedMahalanobis_of_mem_range S hs]
    set q : ℝ := ⟪m₁ - m₀, S.covariancePseudoInverse.toEuclideanLin (m₁ - m₀)⟫
    have hSp := Matrix.posSemidef_covariancePseudoInverse S
    have hq_nonneg : 0 ≤ q := by
      have hdot := hSp.dotProduct_mulVec_nonneg (m₁ - m₀).ofLp
      have happly : (S.covariancePseudoInverse.toEuclideanLin (m₁ - m₀)).ofLp =
          S.covariancePseudoInverse.mulVec (m₁ - m₀).ofLp :=
        Matrix.ofLp_toLpLin (p := 2) (q := 2) S.covariancePseudoInverse (m₁ - m₀)
      dsimp only [q]; rw [EuclideanSpace.inner_eq_star_dotProduct, happly, dotProduct_comm]
      simpa [Matrix.toLin'_apply] using hdot
    rw [psiExt_ofReal hq_nonneg, ← channelCapacity_gaussianBinaryChannel1D hq_nonneg]
    rcases hq_nonneg.eq_or_lt with hq0 | hq_pos
    · have hm_eq : m₁ = m₀ :=
        sub_eq_zero.mp ((inner_covariancePseudoInverse_eq_zero_iff hS hs).mp hq0.symm)
      have hW_const : gaussianBinaryChannel m₀ m₁ S =
          Kernel.const Bool (multivariateGaussian m₀ S) := by
        ext b : 1; cases b <;> simp [hm_eq]
      have h1D_const : gaussianBinaryChannel1D q = Kernel.const Bool (gaussianReal 0 1) := by
        ext b : 1; cases b <;> simp [← hq0]
      rw [hW_const, h1D_const, channelCapacity_const, channelCapacity_const]
    · obtain ⟨⟨T, hT_meas, hmap⟩, ⟨κ_rev, hκ_markov, hcomp⟩⟩ :=
        gaussianBinaryChannel_eq_map_and_comp m₀ m₁ hS hs hq_pos
      refine le_antisymm ?_ ?_
      · rw [← hcomp]; exact channelCapacity_comp_le (gaussianBinaryChannel1D q) κ_rev
      · rw [← hmap]; exact channelCapacity_map_le (gaussianBinaryChannel m₀ m₁ S) hT_meas
  · rw [extendedMahalanobis_of_not_mem_range S hs, psiExt_top]
    exact channelCapacity_gaussianBinaryChannel_of_not_mem_range m₀ m₁ hS hs

end BinaryUniversalAndGaussian

end Papers.arxiv_2610_28991
