module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Bou-Rabee, Sonja Cox, Roy Schieven,
   "On couplings for kinetic Langevin diffusions", arXiv:2605.31088v1,
   https://arxiv.org/abs/2605.31088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import PaperLib.Probability.LinearQuadraticGaussian.Picard
public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2605_31088.KineticLangevinSDE.TransitionSemigroup
public import Papers.arxiv_2605_31088.Preliminaries
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.ItoProcess
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultiExponentialCLT
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Finance.SimpleStrategy.Basic

/-!
# Canonical Wiener Space, Global Strong Solutions, and Fixed-Time Gaussian Transition Laws

Canonical $2d$-dimensional continuous Wiener space, independence of cross-orthogonal filtered
Brownian motions, Duhamel representation and fixed-time Gaussian transition laws for autonomous
linear additive-noise SDEs, and global strong solutions $Z_t \sim \mathcal{N}(e^{tA} z, \Sigma_t)$
for the quadratic kinetic Langevin SDE in `arXiv:2605.31088`.

## Main declarations

* `CanonicalWienerSpace`, `canonicalProductWienerMeasure`, `canonicalProductWienerMeasure_def`,
  `canonicalWienerCoord`, `canonicalWienerFiltration`,
  `isFilteredIndepPreBrownian_canonicalWienerCoord`,
  `isCrossOrthogonalBrownian_canonicalWienerCoord`: canonical product Wiener space.
* `isFilteredIndepPreBrownian_of_isCrossOrthogonal`: equivalence of cross-orthogonality and
  filtered independence for families of filtered pre-Brownian motions.
* `autonomousLinearAdditiveSDE_ae_eq_duhamel`, `hasLaw_autonomousLinearAdditiveSDE`: Duhamel
  representation and fixed-time Gaussian transition law for general autonomous linear
  additive-noise SDEs.
* `kineticLangevinSol`, `isLinearItoSDESolution_kineticLangevinSol`, `hasLaw_kineticLangevin_eval`,
  `hasLaw_kineticLangevinSol_eval`: global strong solution and fixed-time Gaussian transition laws.

## Source correspondence

* `Paper_BouRabeeCoxSchieven.tex`
  (`\label{sec: non-optimality Markovian couplings}`):
  `\eqref{eq: kinetic Langevin with quadratic potential (as matrix)}` and
  `\eqref{eq: free kinetic Langevin mean and covariance matrices}`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Finset Matrix TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2605_31088

/-- Deterministic continuous functions on $[0, \infty)$ are `BrownianIntegrable`. -/
lemma brownianIntegrable_det_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {g : ℝ → ℝ} (hg : Continuous g) :
    BrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ g s) := by
  have hpred : IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ g s) := by
    change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ g p.1)
    exact (hg.comp NNReal.continuous_coe).measurable.comp
      ℱ.measurable_fst_predictable |>.stronglyMeasurable
  refine ⟨hpred, fun T ↦ ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn : ContinuousOn g (Set.Icc (0 : ℝ) T))
  have hae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
      ‖(Function.uncurry fun (s : ℝ≥0) (_ : Ω) ↦ g s) p‖ ≤ C := by
    have htm : ∀ᵐ u : ℝ≥0 ∂(timeMeasure T), u ∈ Set.Ioc 0 T := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    exact (Measure.quasiMeasurePreserving_fst.ae htm).mono fun p hp ↦
      hC p.1 ⟨hp.1.le, hp.2⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  exact MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable C hae

/-- Integral over `Set.Ioc a b` wrt `nnvolume` equals `intervalIntegral` over `a..b`. -/
lemma integral_Ioc_nnvolume_eq_intervalIntegral {a b : ℝ≥0} (hab : a ≤ b) (g : ℝ → ℝ) :
    ∫ s in Set.Ioc a b, g s ∂nnvolume = ∫ s in (a : ℝ)..(b : ℝ), g s := by
  let f : ℝ≥0 → ℝ := (Set.Ioi a).indicator (fun s : ℝ≥0 ↦ g s)
  have hL : ∫ s in Set.Ioc 0 b, f s ∂nnvolume = ∫ s in Set.Ioc a b, g s ∂nnvolume := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1; ext s
    by_cases hs : s ∈ Set.Ioc a b
    · have hs0 : s ∈ Set.Ioc 0 b := ⟨zero_le.trans_lt hs.1, hs.2⟩
      simp [f, hs, hs0, hs.1]
    · by_cases hs0 : s ∈ Set.Ioc 0 b
      · have hnot : ¬ a < s := fun ha ↦ hs ⟨ha, hs0.2⟩
        simp [f, hs, hs0, hnot]
      · simp [f, hs, hs0]
  have hR : ∫ s in Set.Ioc (0 : ℝ) b, f s.toNNReal = ∫ s in (a : ℝ)..(b : ℝ), g s := by
    rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab),
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1; ext s
    by_cases hs : s ∈ Set.Ioc (a : ℝ) b
    · have hs0 : s ∈ Set.Ioc (0 : ℝ) b := ⟨(NNReal.coe_nonneg a).trans_lt hs.1, hs.2⟩
      have hsa : a < s.toNNReal := (Real.lt_toNNReal_iff_coe_lt).mpr hs.1
      simp [f, hs, hs0, hsa, Real.coe_toNNReal s hs0.1.le]
    · by_cases hs0 : s ∈ Set.Ioc (0 : ℝ) b
      · have hnot : ¬ a < s.toNNReal :=
          fun ha ↦ hs ⟨(Real.lt_toNNReal_iff_coe_lt).mp ha, hs0.2⟩
        simp [f, hs, hs0, hnot]
      · simp [f, hs, hs0]
  have htm := integral_timeMeasure_eq_setIntegral b f
  rw [timeMeasure_def, ← nnvolume_def] at htm
  exact hL.symm.trans (htm.trans hR)

/-- Finite-sum linearity of the Brownian Itô integral up to a.e. equality. -/
lemma itoIntegral_finsetSum_ae {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (s : Finset ι) (H : ι → ℝ≥0 → Ω → ℝ) (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i))
    (t : ℝ≥0) :
    hW.itoIntegral (fun r ω ↦ ∑ i ∈ s, H i r ω) t =ᵐ[P]
      fun ω ↦ ∑ i ∈ s, hW.itoIntegral (H i) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (hW.itoIntegral_zero_indist hc).ae_eq_eval t
  | insert a s ha ih =>
    have hHa : BrownianIntegrable ℱ P (H a) := hH a (Finset.mem_insert_self a s)
    have hHs : BrownianIntegrable ℱ P (fun r ω ↦ ∑ i ∈ s, H i r ω) := by
      have hind : ∀ u : Finset ι, (∀ i ∈ u, BrownianIntegrable ℱ P (H i)) →
          BrownianIntegrable ℱ P (fun r ω ↦ ∑ i ∈ u, H i r ω) := by
        intro u hu
        induction u using Finset.induction_on with
        | empty =>
          exact brownianIntegrable_det_continuous (ℱ := ℱ) (P := P)
            (g := fun _ ↦ 0) continuous_const
        | insert b u hb ihu =>
          have hsum_eq : (fun r ω ↦ ∑ i ∈ insert b u, H i r ω) =
              fun r ω ↦ H b r ω + ∑ i ∈ u, H i r ω := by
            ext r ω; exact Finset.sum_insert hb
          rw [hsum_eq]
          exact (hu b (Finset.mem_insert_self b u)).add
            (ihu fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
      exact hind s fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun r ω ↦ ∑ i ∈ insert a s, H i r ω) =
        H a + fun r ω ↦ ∑ i ∈ s, H i r ω := by
      ext r ω; exact Finset.sum_insert ha
    rw [hsum_eq]
    filter_upwards [(hW.itoIntegral_add_indist hc hHa hHs).ae_eq_eval t,
      ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)] with ω hadd hih
    simp only [Pi.add_apply] at hadd
    rw [hadd, hih, Finset.sum_insert ha]

/-- Canonical multi-dimensional continuous Wiener space
$C(\mathbb{R}_{\ge 0}, \mathbb{R})^\kappa$. -/
abbrev CanonicalWienerSpace (κ : Type*) :=
  κ → C(ℝ≥0, ℝ)

/-- Product canonical Wiener probability measure on `CanonicalWienerSpace κ`. -/
@[expose] def canonicalProductWienerMeasure (κ : Type*) [Fintype κ] :
    Measure (CanonicalWienerSpace κ) :=
  Measure.pi fun _ : κ ↦ canonicalWienerMeasure

theorem canonicalProductWienerMeasure_def (κ : Type*) [Fintype κ] :
    canonicalProductWienerMeasure κ = Measure.pi fun _ : κ ↦ canonicalWienerMeasure :=
  rfl

instance instIsProbabilityMeasureCanonicalProductWienerMeasure (κ : Type*) [Fintype κ] :
    IsProbabilityMeasure (canonicalProductWienerMeasure κ) := by
  rw [canonicalProductWienerMeasure_def]; infer_instance

/-- Coordinate evaluation process $W^{(k)}_t(\omega) = \omega_k(t)$ on `CanonicalWienerSpace κ`. -/
@[expose] def canonicalWienerCoord {κ : Type*} (k : κ) (t : ℝ≥0)
    (ω : CanonicalWienerSpace κ) : ℝ :=
  ω k t

@[simp] theorem canonicalWienerCoord_apply {κ : Type*} (k : κ) (t : ℝ≥0)
    (ω : CanonicalWienerSpace κ) :
    canonicalWienerCoord k t ω = ω k t :=
  rfl

private lemma canonicalWienerCoord_stronglyMeasurable (κ : Type*) [Countable κ] (u : ℝ≥0) :
    StronglyMeasurable (fun (ω : CanonicalWienerSpace κ) (k : κ) ↦
      canonicalWienerCoord k u ω) :=
  (Measurable.of_eval fun k ↦
    (ContinuousMap.measurable_eval u).comp (measurable_pi_apply k)).stronglyMeasurable

/-- Natural filtration on `CanonicalWienerSpace κ` generated by all coordinate evaluations. -/
def canonicalWienerFiltration (κ : Type*) [Countable κ] :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (CanonicalWienerSpace κ)) :=
  Filtration.natural
    (fun u (ω : CanonicalWienerSpace κ) (k : κ) ↦ canonicalWienerCoord k u ω)
    (canonicalWienerCoord_stronglyMeasurable κ)

theorem continuous_canonicalWienerCoord {κ : Type*} (k : κ) (ω : CanonicalWienerSpace κ) :
    Continuous (fun t ↦ canonicalWienerCoord k t ω) :=
  (ω k).continuous

/-- Coordinate processes on `CanonicalWienerSpace κ` form an independent filtered pre-Brownian
family with respect to `canonicalWienerFiltration κ` and `canonicalProductWienerMeasure κ`. -/
theorem isFilteredIndepPreBrownian_canonicalWienerCoord (κ : Type*) [Fintype κ] :
    IsFilteredIndepPreBrownian (canonicalWienerFiltration κ) (canonicalWienerCoord (κ := κ))
      (canonicalProductWienerMeasure κ) := by
  have hind : IsIndepPreBrownian (canonicalWienerCoord (κ := κ))
      (canonicalProductWienerMeasure κ) := by
    refine ⟨inferInstance, fun i ↦ ?_, ?_⟩
    · have hmp : MeasurePreserving (Function.eval i)
          (canonicalProductWienerMeasure κ) canonicalWienerMeasure :=
        measurePreserving_eval (fun _ : κ ↦ canonicalWienerMeasure) i
      refine { hasLaw := fun I ↦ ?_ }
      have hm : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ I.restrict (ω ·)) :=
        Measurable.of_eval fun j ↦ ContinuousMap.measurable_eval (j : ℝ≥0)
      refine { aemeasurable := (hm.comp (measurable_pi_apply i)).aemeasurable, map_eq := ?_ }
      change Measure.map ((fun ω : C(ℝ≥0, ℝ) ↦ I.restrict (ω ·)) ∘ Function.eval i)
          (canonicalProductWienerMeasure κ) = _
      rw [← Measure.map_map hm (measurable_pi_apply i), hmp.map_eq]
      exact (isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw I).map_eq
    · exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp
        (fun _ (path : C(ℝ≥0, ℝ)) t ↦ path t)
        (fun _ ↦ Measurable.of_eval fun t ↦ ContinuousMap.measurable_eval t)
  exact hind.isFilteredIndepPreBrownian_natural (canonicalWienerCoord_stronglyMeasurable κ)

/-- Coordinate processes on `CanonicalWienerSpace κ` are pairwise cross-orthogonal filtered
Brownian motions. -/
theorem isCrossOrthogonalBrownian_canonicalWienerCoord (κ : Type*) [Fintype κ] :
    IsCrossOrthogonalBrownian (canonicalWienerFiltration κ) (canonicalWienerCoord (κ := κ))
      (canonicalProductWienerMeasure κ)
      (fun k ↦ (isFilteredIndepPreBrownian_canonicalWienerCoord κ).coord_isFilteredPreBrownianReal
        k) := by
  rw [isCrossOrthogonalBrownian_iff]
  intro k₁ k₂ hne H₁ H₂ hH₁ hH₂ t
  exact (isFilteredIndepPreBrownian_canonicalWienerCoord κ).integral_itoIntegral_mul_of_ne
    hne (.of_forall fun ω ↦ continuous_canonicalWienerCoord k₁ ω)
    (.of_forall fun ω ↦ continuous_canonicalWienerCoord k₂ ω) hH₁ hH₂ t

/-- Cross-orthogonal filtered pre-Brownian motions with continuous sample paths form an
independent filtered pre-Brownian family. -/
theorem isFilteredIndepPreBrownian_of_isCrossOrthogonal {ι Ω : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW) :
    IsFilteredIndepPreBrownian ℱ W P := by
  classical
  cases nonempty_fintype ι
  refine ⟨inferInstance, fun k ↦ (hW k).toIsPreBrownianReal, fun k ↦ (hW k).adapted,
    fun s t hst ↦ ?_⟩
  have hunit_bm : ∀ u : ι → ℝ, ∑ k : ι, u k ^ 2 = 1 →
      IsFilteredPreBrownianReal ℱ (fun q ω ↦ ∑ k : ι, u k * W k q ω) P := by
    intro u hu
    let Y : ℝ≥0 → Ω → ℝ := fun q ω ↦ ∑ k : ι, u k * W k q ω
    have hadp : Adapted ℱ Y := fun q ↦
      Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_const.mul ((hW k).adapted q)
    have hc : ∀ᵐ ω ∂P, Continuous (fun q ↦ Y q ω) := by
      filter_upwards [ae_all_iff.mpr hW_cont] with ω hω
      exact continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (hω k)
    have h0 : Y 0 =ᵐ[P] 0 := by
      filter_upwards [ae_all_iff.mpr fun k ↦ (hW k).eval_zero_ae_eq_zero] with ω hω
      simp [Y, hω]
    have hMY : Martingale Y ℱ P := by
      have hind : ∀ s : Finset ι, Martingale (fun q ω ↦ ∑ k ∈ s, u k * W k q ω) ℱ P := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using martingale_const ℱ P (0 : ℝ)
        | insert a s ha ih =>
          have heq : (fun q ω ↦ ∑ k ∈ insert a s, u k * W k q ω) =
              (fun q ω ↦ u a * W a q ω) + (fun q ω ↦ ∑ k ∈ s, u k * W k q ω) := by
            ext q ω; simp [Finset.sum_insert ha]
          rw [heq]; exact (Martingale.smul (u a) (hW a).martingale).add ih
      exact hind Finset.univ
    have hY_lp : ∀ q : ℝ≥0, MemLp (Y q) 2 P := fun q ↦
      memLp_finsetSum Finset.univ fun k _ ↦
        ((hW k).hasLaw_eval q).hasGaussianLaw.memLp_two.const_mul (u k)
    have hYsq_sm : StronglyAdapted ℱ (fun q ω ↦ Y q ω ^ 2 - (q : ℝ)) := fun q ↦
      (((hadp q).pow_const 2).stronglyMeasurable).sub stronglyMeasurable_const
    have hYsq_mart : Martingale (fun q ω ↦ Y q ω ^ 2 - (q : ℝ)) ℱ P := by
      refine ⟨hYsq_sm, fun q₁ q₂ hq12 ↦ (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le q₁)
        ((hY_lp q₂).integrable_sq.sub (integrable_const _))
        (fun _ _ _ ↦ ((hY_lp q₁).integrable_sq.sub (integrable_const _)).integrableOn)
        (fun B hB _ ↦ ?_)
        (hYsq_sm q₁).aestronglyMeasurable).symm⟩
      have hB_mΩ : MeasurableSet B := ℱ.le q₁ B hB
      have hcross_term : ∫ ω in B, Y q₁ ω * (Y q₂ ω - Y q₁ ω) ∂P = 0 := by
        have hBY_sm : StronglyMeasurable[ℱ q₁] (B.indicator (Y q₁)) :=
          (hadp q₁).stronglyMeasurable.indicator hB
        have hBY_lp : MemLp (B.indicator (Y q₁)) 2 P :=
          MemLp.indicator hB_mΩ.nullMeasurableSet (hY_lp q₁)
        have hdiff_lp : MemLp (Y q₂ - Y q₁) 2 P := (hY_lp q₂).sub (hY_lp q₁)
        have hint1 : Integrable (fun ω ↦ B.indicator (Y q₁) ω * (Y q₂ ω - Y q₁ ω)) P :=
          hBY_lp.integrable_mul hdiff_lp
        have hint2 : Integrable (Y q₂ - Y q₁) P := hdiff_lp.integrable one_le_two
        have hce : P[fun ω ↦ B.indicator (Y q₁) ω * (Y q₂ ω - Y q₁ ω) | ℱ q₁] =ᵐ[P] 0 := by
          refine (condExp_mul_of_stronglyMeasurable_left hBY_sm hint1 hint2).trans ?_
          have hsub_ce : P[Y q₂ - Y q₁ | ℱ q₁] =ᵐ[P] 0 := by
            refine (condExp_sub ((hY_lp q₂).integrable one_le_two)
              ((hY_lp q₁).integrable one_le_two) (ℱ q₁)).trans ?_
            rw [condExp_of_stronglyMeasurable (ℱ.le q₁) (hadp q₁).stronglyMeasurable
              ((hY_lp q₁).integrable one_le_two)]
            filter_upwards [hMY.condExp_ae_eq hq12] with ω h1
            simp [h1]
          filter_upwards [hsub_ce] with ω hω
          change B.indicator (Y q₁) ω * P[Y q₂ - Y q₁ | ℱ q₁] ω = 0
          simp only [Pi.zero_apply] at hω
          rw [hω, mul_zero]
        calc ∫ ω in B, Y q₁ ω * (Y q₂ ω - Y q₁ ω) ∂P
            = ∫ ω, B.indicator (fun ω ↦ Y q₁ ω * (Y q₂ ω - Y q₁ ω)) ω ∂P :=
              (integral_indicator hB_mΩ).symm
          _ = ∫ ω, B.indicator (Y q₁) ω * (Y q₂ ω - Y q₁ ω) ∂P := by
              congr 1; ext ω; by_cases hω : ω ∈ B <;> simp [hω]
          _ = ∫ ω, P[fun ω ↦ B.indicator (Y q₁) ω * (Y q₂ ω - Y q₁ ω) | ℱ q₁] ω ∂P :=
              (integral_condExp (ℱ.le q₁)).symm
          _ = 0 := by rw [integral_congr_ae hce]; simp
      have hinc_sq : ∫ ω in B, (Y q₂ ω - Y q₁ ω) ^ 2 ∂P = P.real B * ((q₂ : ℝ) - q₁) := by
        let τ : ℕ → ℝ≥0 := fun j ↦ if j = 0 then q₁ else q₂
        have hτ : MonotoneOn τ (Set.Iic 1) := fun a _ b _ hab ↦ by
          dsimp [τ]; split_ifs with h1 h2 h2 <;> [exact le_rfl; exact hq12; omega; exact le_rfl]
        let ξ₁ : Ω → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
        let ξ₂ : Ω → ℝ := fun _ ↦ (1 : ℝ)
        have hξ₁_sm : StronglyMeasurable[ℱ q₁] ξ₁ := stronglyMeasurable_const.indicator hB
        have hξ₁_lp : MemLp ξ₁ 2 P := MemLp.indicator hB_mΩ.nullMeasurableSet (memLp_const (1 : ℝ))
        let H₁ : ℝ≥0 → Ω → ℝ := simpleHolding τ 1 (fun _ ↦ ξ₁)
        let H₂ : ℝ≥0 → Ω → ℝ := simpleHolding τ 1 (fun _ ↦ ξ₂)
        have hH₁ : BrownianIntegrable ℱ P H₁ :=
          brownianIntegrable_simpleHolding (fun j hj ↦ by
            obtain rfl := Nat.lt_one_iff.mp hj; simpa [τ] using hξ₁_sm) (fun _ _ ↦ hξ₁_lp)
        have hH₂ : BrownianIntegrable ℱ P H₂ :=
          brownianIntegrable_simpleHolding (fun _ _ ↦ stronglyMeasurable_const)
            (fun _ _ ↦ memLp_const 1)
        have hpair : ∀ k₁ k₂ : ι,
            ∫ ω in B, (W k₁ q₂ ω - W k₁ q₁ ω) * (W k₂ q₂ ω - W k₂ q₁ ω) ∂P =
              if k₁ = k₂ then P.real B * ((q₂ : ℝ) - q₁) else 0 := by
          intro k₁ k₂
          rcases eq_or_ne k₁ k₂ with rfl | heq
          · simp only [↓reduceIte]
            have hsq := (hW k₁).integral_sq_mul_sub hq12 hξ₁_sm
            have hB_sq : ∫ ω, ξ₁ ω ^ 2 ∂P = P.real B := by
              have heq : (fun ω ↦ ξ₁ ω ^ 2) = B.indicator (fun _ ↦ (1 : ℝ)) := by
                ext ω; by_cases hω : ω ∈ B <;> simp [ξ₁, hω]
              rw [heq, integral_indicator hB_mΩ, setIntegral_const, smul_eq_mul, mul_one]
            calc ∫ ω in B, (W k₁ q₂ ω - W k₁ q₁ ω) * (W k₁ q₂ ω - W k₁ q₁ ω) ∂P
                = ∫ ω, B.indicator (fun ω ↦ (W k₁ q₂ ω - W k₁ q₁ ω) *
                    (W k₁ q₂ ω - W k₁ q₁ ω)) ω ∂P := (integral_indicator hB_mΩ).symm
              _ = ∫ ω, (ξ₁ ω * (W k₁ q₂ ω - W k₁ q₁ ω)) ^ 2 ∂P := by
                  congr 1; ext ω; by_cases hω : ω ∈ B <;> simp [ξ₁, hω, sq]
              _ = P.real B * ((q₂ : ℝ) - q₁) := by rw [hsq, hB_sq]
          · simp only [heq, ↓reduceIte]
            have hae₁ : (hW k₁).itoIntegral H₁ q₂ =ᵐ[P]
                fun ω ↦ ξ₁ ω * (W k₁ q₂ ω - W k₁ q₁ ω) := by
              filter_upwards [((hW k₁).itoIntegral_simpleHolding_indist (hW_cont k₁) hτ
                (fun j hj ↦ by obtain rfl := Nat.lt_one_iff.mp hj; simpa [τ] using hξ₁_sm)
                (fun _ _ ↦ hξ₁_lp)).ae_eq_eval q₂] with ω hsh
              simpa [simpleGains_def, τ, min_eq_left hq12] using hsh
            have hae₂ : (hW k₂).itoIntegral H₂ q₂ =ᵐ[P]
                fun ω ↦ W k₂ q₂ ω - W k₂ q₁ ω := by
              filter_upwards [((hW k₂).itoIntegral_simpleHolding_indist (hW_cont k₂) hτ
                (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ memLp_const 1)).ae_eq_eval
                q₂] with ω hsh
              simpa [simpleGains_def, τ, ξ₂, min_eq_left hq12] using hsh
            have horth := isCrossOrthogonalBrownian_iff.mp hW_orth k₁ k₂ heq H₁ H₂ hH₁ hH₂ q₂
            have hcongr : (fun ω ↦ (hW k₁).itoIntegral H₁ q₂ ω * (hW k₂).itoIntegral H₂ q₂ ω) =ᵐ[P]
                fun ω ↦ B.indicator
                  (fun ω ↦ (W k₁ q₂ ω - W k₁ q₁ ω) * (W k₂ q₂ ω - W k₂ q₁ ω)) ω := by
              filter_upwards [hae₁, hae₂] with ω h1 h2
              rw [h1, h2]
              by_cases hω : ω ∈ B <;> simp [ξ₁, hω]
            rw [← integral_indicator hB_mΩ, ← integral_congr_ae hcongr]
            exact horth
        have hexpand : ∀ ω, (Y q₂ ω - Y q₁ ω) ^ 2 = ∑ k₁ : ι, ∑ k₂ : ι,
            u k₁ * u k₂ * ((W k₁ q₂ ω - W k₁ q₁ ω) * (W k₂ q₂ ω - W k₂ q₁ ω)) := fun ω ↦ by
          have hsub : Y q₂ ω - Y q₁ ω = ∑ k : ι, u k * (W k q₂ ω - W k q₁ ω) := by
            simp only [Y, ← Finset.sum_sub_distrib, ← mul_sub]
          rw [hsub, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
        have hint_term : ∀ k₁ k₂ : ι, Integrable (fun ω ↦
            u k₁ * u k₂ * ((W k₁ q₂ ω - W k₁ q₁ ω) * (W k₂ q₂ ω - W k₂ q₁ ω))) P :=
          fun k₁ k₂ ↦ ((((hW k₁).hasLaw_eval q₂).hasGaussianLaw.memLp_two.sub
            ((hW k₁).hasLaw_eval q₁).hasGaussianLaw.memLp_two).integrable_mul
            (((hW k₂).hasLaw_eval q₂).hasGaussianLaw.memLp_two.sub
              ((hW k₂).hasLaw_eval q₁).hasGaussianLaw.memLp_two)).const_mul _
        simp_rw [hexpand]
        rw [integral_finsetSum Finset.univ fun k₁ _ ↦
          integrable_finsetSum Finset.univ fun k₂ _ ↦ (hint_term k₁ k₂).integrableOn]
        calc ∑ k₁ : ι, ∫ ω in B, ∑ k₂ : ι,
              u k₁ * u k₂ * ((W k₁ q₂ ω - W k₁ q₁ ω) * (W k₂ q₂ ω - W k₂ q₁ ω)) ∂P
            = ∑ k₁ : ι, ∑ k₂ : ι, u k₁ * u k₂ *
                ∫ ω in B, (W k₁ q₂ ω - W k₁ q₁ ω) * (W k₂ q₂ ω - W k₂ q₁ ω) ∂P := by
              refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
              rw [integral_finsetSum Finset.univ fun k₂ _ ↦ (hint_term k₁ k₂).integrableOn]
              exact Finset.sum_congr rfl fun k₂ _ ↦ integral_const_mul _ _
          _ = ∑ k₁ : ι, ∑ k₂ : ι, u k₁ * u k₂ *
                (if k₁ = k₂ then P.real B * ((q₂ : ℝ) - q₁) else 0) := by
              simp_rw [hpair]
          _ = (∑ k₁ : ι, u k₁ ^ 2) * (P.real B * ((q₂ : ℝ) - q₁)) := by
              simp [sq, Finset.sum_mul]
          _ = P.real B * ((q₂ : ℝ) - q₁) := by rw [hu, one_mul]
      have hsq_eq : ∫ ω in B, Y q₂ ω ^ 2 ∂P - ∫ ω in B, Y q₁ ω ^ 2 ∂P =
          P.real B * ((q₂ : ℝ) - q₁) := by
        rw [← integral_sub (hY_lp q₂).integrable_sq.integrableOn
          (hY_lp q₁).integrable_sq.integrableOn]
        have hrew : (fun ω ↦ Y q₂ ω ^ 2 - Y q₁ ω ^ 2) =
            fun ω ↦ (Y q₂ ω - Y q₁ ω) ^ 2 + 2 * (Y q₁ ω * (Y q₂ ω - Y q₁ ω)) := by
          ext ω; ring
        have h1 : IntegrableOn (fun ω ↦ (Y q₂ ω - Y q₁ ω) ^ 2) B P :=
          ((hY_lp q₂).sub (hY_lp q₁)).integrable_sq.integrableOn
        have h2 : IntegrableOn (fun ω ↦ 2 * (Y q₁ ω * (Y q₂ ω - Y q₁ ω))) B P :=
          ((hY_lp q₁).integrable_mul ((hY_lp q₂).sub (hY_lp q₁))).const_mul 2 |>.integrableOn
        rw [hrew, integral_add h1 h2, integral_const_mul, hinc_sq, hcross_term, mul_zero, add_zero]
      simp only [Pi.sub_apply]
      rw [integral_sub (hY_lp q₁).integrable_sq.integrableOn (integrable_const _).integrableOn,
        integral_sub (hY_lp q₂).integrable_sq.integrableOn (integrable_const _).integrableOn,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
      linarith
    exact (isFilteredPreBrownianReal_iff_martingale_and_sq_sub hadp hc h0).mpr
      ⟨hMY, hY_lp, hYsq_mart⟩
  have hchar : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q]
      (hQ_law : ∀ c : ι → ℝ, HasLaw (fun ω ↦ ∑ k : ι, c k * (W k t ω - W k s ω))
        (gaussianReal 0 (NNReal.mk (∑ k : ι, c k ^ 2)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) * (t - s)))
        Q),
      Q.map (fun ω ↦ WithLp.toLp 2 fun k : ι ↦ W k t ω - W k s ω) =
        (Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)).map (WithLp.toLp 2) := by
    intro Q _ hQ_law
    have hm : Measurable (fun ω ↦ WithLp.toLp 2 fun k : ι ↦ W k t ω - W k s ω) :=
      (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun k ↦
          (((hW k).adapted t).mono (ℱ.le t) le_rfl).sub
            (((hW k).adapted s).mono (ℱ.le s) le_rfl))
    apply Measure.ext_of_charFun
    ext ξ
    rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop),
      charFun_apply, integral_map (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.aemeasurable
        (by fun_prop)]
    have hinner_eq : (fun ω ↦ Complex.exp (⟪WithLp.toLp 2 fun k : ι ↦ W k t ω - W k s ω, ξ⟫ *
        Complex.I)) =
        fun ω ↦ Complex.exp ((1 : ℝ) *
          ((∑ k : ι, ξ.ofLp k * (W k t ω - W k s ω) : ℝ) : ℂ) * Complex.I) := by
      ext ω
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_one, one_mul]
    have hlaw_ξ := hQ_law ξ.ofLp
    have hL : ∫ ω, Complex.exp (⟪WithLp.toLp 2 fun k : ι ↦ W k t ω - W k s ω, ξ⟫ *
        Complex.I) ∂Q =
        Complex.exp (-((∑ k : ι, ξ.ofLp k ^ 2) * ((t : ℝ) - s) / 2)) := by
      rw [hinner_eq]
      have hcf : ∫ ω, Complex.exp ((1 : ℝ) *
            ((∑ k : ι, ξ.ofLp k * (W k t ω - W k s ω) : ℝ) : ℂ) * Complex.I) ∂Q =
          charFun (Q.map fun ω ↦ ∑ k : ι, ξ.ofLp k * (W k t ω - W k s ω)) 1 := by
        rw [charFun_apply_real, integral_map hlaw_ξ.aemeasurable (by fun_prop)]
      rw [hcf, hlaw_ξ.map_eq, charFun_gaussianReal]
      congr 1
      rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_sub hst]
      push_cast
      ring
    have hR : ∫ x : ι → ℝ, Complex.exp (⟪WithLp.toLp 2 x, ξ⟫ * Complex.I)
        ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)) =
        Complex.exp (-((∑ k : ι, ξ.ofLp k ^ 2) * ((t : ℝ) - s) / 2)) := by
      have hexp_prod : ∀ x : ι → ℝ, Complex.exp (⟪WithLp.toLp 2 x, ξ⟫ * Complex.I) =
          ∏ k : ι, Complex.exp ((ξ.ofLp k : ℂ) * (x k : ℂ) * Complex.I) := fun x ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
          Complex.ofReal_mul, Finset.sum_mul, Complex.exp_sum]
      simp_rw [hexp_prod]
      rw [integral_fintype_prod_eq_prod (f := fun k (y : ℝ) ↦
        Complex.exp ((ξ.ofLp k : ℂ) * (y : ℂ) * Complex.I))]
      have hterm : ∀ k : ι, ∫ x : ℝ, Complex.exp ((ξ.ofLp k : ℂ) * (x : ℂ) * Complex.I)
          ∂(gaussianReal 0 (t - s)) =
          Complex.exp (-((ξ.ofLp k ^ 2) * ((t : ℝ) - s) / 2)) := fun k ↦ by
        rw [← charFun_apply_real, charFun_gaussianReal]
        congr 1
        rw [NNReal.coe_sub hst]
        push_cast
        ring
      simp_rw [hterm, ← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    exact hL.trans hR.symm
  have hP_law : ∀ c : ι → ℝ, HasLaw (fun ω ↦ ∑ k : ι, c k * (W k t ω - W k s ω))
      (gaussianReal 0
        (NNReal.mk (∑ k : ι, c k ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) * (t - s))) P := by
    intro c
    by_cases hc0 : ∑ k : ι, c k ^ 2 = 0
    · have hck : ∀ k, c k = 0 := fun k ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hc0 k (Finset.mem_univ k))
      have hv0 : NNReal.mk (∑ k : ι, c k ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) *
          (t - s) = 0 := by ext; simp [hc0]
      have hfn0 : (fun ω ↦ ∑ k : ι, c k * (W k t ω - W k s ω)) = fun _ ↦ (0 : ℝ) := by
        ext ω; simp [hck]
      rw [hfn0, hv0, gaussianReal_zero_var]
      exact { aemeasurable := measurable_const.aemeasurable,
              map_eq := by rw [Measure.map_const, measure_univ, one_smul] }
    · have hc_pos : 0 < ∑ k : ι, c k ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hc0)
      set r := √(∑ k : ι, c k ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hc_pos
      have hu : ∑ k : ι, (c k / r) ^ 2 = 1 := by
        simp_rw [div_pow, ← Finset.sum_div]
        rw [show r ^ 2 = ∑ k : ι, c k ^ 2 from Real.sq_sqrt hc_pos.le, div_self hc_pos.ne']
      have hY := hunit_bm (fun k ↦ c k / r) hu
      have hscaled := gaussianReal_const_mul (hY.hasLaw_sub_of_le hst) r
      have hfun : (fun ω ↦ r * (((fun ω ↦ ∑ k : ι, (c k / r) * W k t ω) -
          (fun ω ↦ ∑ k : ι, (c k / r) * W k s ω)) ω)) =
          fun ω ↦ ∑ k : ι, c k * (W k t ω - W k s ω) := by
        ext ω
        simp only [Pi.sub_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp [hr_pos.ne']
      have hvar : NNReal.mk (r ^ 2) (sq_nonneg r) * (t - s) =
          NNReal.mk (∑ k : ι, c k ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) * (t - s) := by
        ext; simp [r, Real.sq_sqrt hc_pos.le]
      rw [hfun, mul_zero, hvar] at hscaled
      exact hscaled
  have hP_vec := hchar P hP_law
  have hmeas_coord : ∀ k : ι, Measurable (fun ω ↦ W k t ω - W k s ω) := fun k ↦
    (((hW k).adapted t).mono (ℱ.le t) le_rfl).sub (((hW k).adapted s).mono (ℱ.le s) le_rfl)
  have hm_vec : Measurable (fun ω ↦ WithLp.toLp 2 fun k : ι ↦ W k t ω - W k s ω) :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hmeas_coord)
  have hpi_eq : P.map (fun ω k ↦ W k t ω - W k s ω) =
      Measure.pi (fun _ : ι ↦ gaussianReal 0 (t - s)) := by
    have hmap_e : (P.map (fun ω ↦ WithLp.toLp 2 fun k : ι ↦ W k t ω - W k s ω)).map
        (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) =
        P.map (fun ω k ↦ W k t ω - W k s ω) := by
      rw [Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).measurable hm_vec]; rfl
    have hmap_g : ((Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)).map
        (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)).map
        (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) =
        Measure.pi (fun _ : ι ↦ gaussianReal 0 (t - s)) := by
      rw [Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).measurable
        (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable]
      change (Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)).map id = _
      exact Measure.map_id
    rw [← hmap_e, hP_vec, hmap_g]
  refine ⟨?_, ?_⟩
  · refine (iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hmeas_coord k).aemeasurable).mpr ?_
    rw [hpi_eq]
    refine Measure.pi_eq fun E _ ↦ ?_
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have heval_k : P.map (fun ω ↦ W k t ω - W k s ω) =
        (P.map (fun ω j ↦ W j t ω - W j s ω)).map (Function.eval k) := by
      rw [Measure.map_map (measurable_pi_apply k) (measurable_pi_iff.mpr hmeas_coord)]; rfl
    rw [heval_k, hpi_eq, (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 (t - s)) k).map_eq]
  · refine (Indep_iff _ _ P).mpr fun E A ⟨E₀, hE₀, hE⟩ hA ↦ ?_
    have hE_m : MeasurableSet E := hE ▸ hE₀.preimage (measurable_pi_iff.mpr hmeas_coord)
    have hA_m : MeasurableSet A := ℱ.le s A hA
    by_cases hPA : P A = 0
    · simp [measure_mono_null Set.inter_subset_right hPA, hPA]
    · have : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hPA
      have hcond_law : ∀ c : ι → ℝ, HasLaw (fun ω ↦ ∑ k : ι, c k * (W k t ω - W k s ω))
          (gaussianReal 0 (NNReal.mk (∑ k : ι, c k ^ 2)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) * (t - s)))
          (P[|A]) := by
        intro c
        let Z : Ω → ℝ := fun ω ↦ ∑ k : ι, c k * (W k t ω - W k s ω)
        have hZ_meas : Measurable Z := by
          dsimp [Z]; fun_prop
        refine { aemeasurable := hZ_meas.aemeasurable, map_eq := ?_ }
        refine Measure.ext_of_charFun (funext fun θ ↦ ?_)
        rw [charFun_apply_real, integral_map hZ_meas.aemeasurable (by fun_prop)]
        have hZ_law := hP_law c
        have hZ_ind : Indep (.comap Z inferInstance) (ℱ s) P := by
          by_cases hc0 : ∑ k : ι, c k ^ 2 = 0
          · have hck : ∀ k, c k = 0 := fun k ↦ sq_eq_zero_iff.mp
              ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hc0 k
                (Finset.mem_univ k))
            have hZ0 : Z = 0 := funext fun ω ↦ by simp [Z, hck]
            rw [hZ0]
            have hbot : MeasurableSpace.comap (0 : Ω → ℝ) inferInstance ≤ ⊥ := by
              intro U ⟨V, _, hV⟩
              by_cases h0V : (0 : ℝ) ∈ V
              · have : U = Set.univ := by ext ω; simp [← hV, h0V]
                rw [this]; exact @MeasurableSet.univ Ω ⊥
              · have : U = ∅ := by ext ω; simp [← hV, h0V]
                rw [this]; exact @MeasurableSet.empty Ω ⊥
            exact indep_of_indep_of_le_left (indep_bot_left (ℱ s) (μ := P)) hbot
          · have hc_pos : 0 < ∑ k : ι, c k ^ 2 :=
              lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hc0)
            set r := √(∑ k : ι, c k ^ 2)
            have hr_pos : 0 < r := Real.sqrt_pos.mpr hc_pos
            have hu : ∑ k : ι, (c k / r) ^ 2 = 1 := by
              simp_rw [div_pow, ← Finset.sum_div]
              rw [show r ^ 2 = ∑ k : ι, c k ^ 2 from Real.sq_sqrt hc_pos.le, div_self hc_pos.ne']
            have hY := hunit_bm (fun k ↦ c k / r) hu
            have hZeq : Z = (fun x : ℝ ↦ r * x) ∘
                fun ω ↦ (∑ k : ι, (c k / r) * W k t ω) - (∑ k : ι, (c k / r) * W k s ω) := by
              ext ω; simp only [Z, Function.comp_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hr_pos.ne']
            rw [hZeq, ← MeasurableSpace.comap_comp]
            exact indep_of_indep_of_le_left (hY.indep_sub hst) (MeasurableSpace.comap_mono
              (Measurable.comap_le (measurable_const.mul measurable_id)))
        have hind_fun : IndepFun (fun ω ↦ Complex.exp ((θ : ℂ) * (Z ω : ℂ) * Complex.I))
            (A.indicator (fun _ ↦ (1 : ℂ))) P := by
          have h1 : Measurable[MeasurableSpace.comap Z inferInstance]
              (fun ω ↦ Complex.exp ((θ : ℂ) * (Z ω : ℂ) * Complex.I)) :=
            (Complex.continuous_exp.comp ((continuous_const.mul
              Complex.continuous_ofReal).mul continuous_const)).measurable.comp
              (Measurable.of_comap_le le_rfl)
          exact (IndepFun_iff_Indep _ _ P).mpr
            (indep_of_indep_of_le_right (indep_of_indep_of_le_left hZ_ind (Measurable.comap_le h1))
              (Measurable.comap_le (measurable_const.indicator hA)))
        have hint1 : Integrable (fun ω ↦ Complex.exp ((θ : ℂ) * (Z ω : ℂ) * Complex.I)) P :=
          Integrable.of_bound (by fun_prop) 1 (.of_forall fun ω ↦ by
            rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
        have hint2 : Integrable (A.indicator (fun _ ↦ (1 : ℂ))) P :=
          (integrable_const (1 : ℂ)).indicator hA_m
        have hmul := ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_fun
          hint1.aestronglyMeasurable hint2.aestronglyMeasurable
        have hL_eq : ∫ ω, Complex.exp ((θ : ℂ) * (Z ω : ℂ) * Complex.I) ∂(P[|A]) =
            (P.real A)⁻¹ • ∫ ω in A, Complex.exp ((θ : ℂ) * (Z ω : ℂ) * Complex.I) ∂P := by
          rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, measureReal_def]
        have hrew : (fun ω ↦ Complex.exp ((θ : ℂ) * (Z ω : ℂ) * Complex.I) *
            A.indicator (fun _ ↦ (1 : ℂ)) ω) =
            A.indicator (fun ω ↦ Complex.exp ((θ : ℂ) * (Z ω : ℂ) * Complex.I)) := by
          ext ω; by_cases hω : ω ∈ A <;> simp [hω]
        have hA_int_val : ∫ ω, A.indicator (fun _ ↦ (1 : ℂ)) ω ∂P = (P.real A : ℂ) := by
          rw [integral_indicator hA_m, setIntegral_const, Complex.real_smul, mul_one]
        have hPA_real_ne : P.real A ≠ 0 := by
          rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨hPA, measure_ne_top P A⟩
        rw [hL_eq, ← integral_indicator hA_m, ← hrew, hmul, hA_int_val, Complex.real_smul,
          Complex.ofReal_inv, mul_comm _ (P.real A : ℂ), ← mul_assoc,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hPA_real_ne), one_mul,
          ← hZ_law.map_eq, charFun_apply_real, integral_map hZ_meas.aemeasurable (by fun_prop)]
      have hcond_vec := hchar (P[|A]) hcond_law
      have hcond_eq : (P[|A]).map (WithLp.ofLp ∘
          fun ω ↦ WithLp.toLp 2 fun k : ι ↦ W k t ω - W k s ω) =
          (Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)).map
            (WithLp.ofLp ∘ (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)) := by
        rw [← Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).measurable hm_vec,
          ← Measure.map_map (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ)).measurable
            (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable, hcond_vec]
      have hcond_pi : (P[|A]).map (fun ω k ↦ W k t ω - W k s ω) =
          Measure.pi (fun _ : ι ↦ gaussianReal 0 (t - s)) := by
        simpa [Function.comp_def] using hcond_eq
      have hE₀_m : MeasurableSet E₀ := hE₀
      have hmap_cond : (P[|A]) E = (Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)) E₀ := by
        rw [← hE, ← Measure.map_apply (measurable_pi_iff.mpr hmeas_coord) hE₀_m, hcond_pi]
      have hmap_P : P E = (Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)) E₀ := by
        rw [← hE, ← Measure.map_apply (measurable_pi_iff.mpr hmeas_coord) hE₀_m, hpi_eq]
      rw [cond_apply hA_m P E, ← hmap_P] at hmap_cond
      have hPA_ne_top : P A ≠ ⊤ := measure_ne_top P A
      calc P (E ∩ A) = P (A ∩ E) := by rw [Set.inter_comm]
        _ = P A * ((P A)⁻¹ * P (A ∩ E)) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hPA hPA_ne_top, one_mul]
        _ = P A * P E := by rw [hmap_cond]
        _ = P E * P A := mul_comm _ _

private lemma continuous_exp_neg_smul_mulVec_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A₀ : Matrix n n ℝ) (v : n → ℝ) (m : n) :
    Continuous (fun s : ℝ ↦ ((NormedSpace.exp ((-s) • A₀)).mulVec v) m) := by
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finsetSum Finset.univ fun c _ ↦ Continuous.mul ?_ continuous_const
  have heq : (fun s : ℝ ↦ (NormedSpace.exp ((-s) • A₀)) m c) =
      fun s : ℝ ↦ (NormedSpace.exp (s • (-A₀))) m c := by
    ext s; simp [neg_smul, smul_neg]
  rw [heq]
  exact continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_exp_smul_apply (-A₀) s m c).continuousAt

private lemma autonomousLinearAdditiveSDE_ae_eq_factor {n ι Ω : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (A₀ : Matrix n n ℝ) (B : ι → EuclideanSpace ℝ n) (z : EuclideanSpace ℝ n)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (hZ : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ A₀) 0 0 (fun k _ _ ↦ B k) (fun _ ↦ z) Z)
    (t : ℝ≥0) :
    Z t =ᵐ[P] fun ω ↦ (NormedSpace.exp ((t : ℝ) • A₀)).toEuclideanLin
      (z + ∑ k : ι, WithLp.toLp 2 fun m ↦
        (hW k).itoIntegral
          (fun (s : ℝ≥0) (_ : Ω) ↦ ((NormedSpace.exp ((-s : ℝ) • A₀)).mulVec (B k).ofLp) m)
          t ω) := by
  classical
  let E : ℝ → Matrix n n ℝ := fun s ↦ NormedSpace.exp (s • A₀)
  have hE_cont : ∀ a b, Continuous (fun s : ℝ ↦ E s a b) :=
    fun a b ↦ continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_exp_smul_apply A₀ s a b).continuousAt
  let G : ι → n → ℝ → ℝ := fun k m s ↦ ((E (-s)).mulVec (B k).ofLp) m
  have hG_cont : ∀ k m, Continuous (G k m) :=
    fun k m ↦ continuous_exp_neg_smul_mulVec_apply A₀ (B k).ofLp m
  have hG_bi : ∀ k m, BrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ G k m s) :=
    fun k m ↦ brownianIntegrable_det_continuous (hG_cont k m)
  let I : ι → n → ℝ≥0 → Ω → ℝ := fun k m r ω ↦
    (hW k).itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦ G k m s) r ω
  let Y : ℝ≥0 → Ω → EuclideanSpace ℝ n := fun r ω ↦
    z + ∑ k : ι, WithLp.toLp 2 fun m ↦ I k m r ω
  let Zt : ℝ≥0 → Ω → EuclideanSpace ℝ n := fun r ω ↦ (E r).toEuclideanLin (Y r ω)
  have hZt_coord : ∀ (i : n) (r : ℝ≥0) (ω : Ω),
      (Zt r ω).ofLp i = ∑ m : n, E r i m * (z.ofLp m + ∑ k : ι, I k m r ω) := by
    intro i r ω
    simp only [Zt, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Y, WithLp.ofLp_add,
      WithLp.ofLp_sum, Finset.sum_apply, Pi.add_apply]
  have hZt_pred : ∀ i : n, IsStronglyPredictable ℱ (fun r ω ↦ (Zt r ω).ofLp i) := by
    intro i
    simp_rw [hZt_coord i]
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun m _ ↦ ?_
    have hE_pred : IsStronglyPredictable ℱ (fun (r : ℝ≥0) (_ : Ω) ↦ E r i m) := by
      change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ E p.1 i m)
      exact ((hE_cont i m).comp NNReal.continuous_coe).measurable.comp
        ℱ.measurable_fst_predictable |>.stronglyMeasurable
    have hY_pred : IsStronglyPredictable ℱ (fun r ω ↦ z.ofLp m + ∑ k : ι, I k m r ω) :=
      stronglyMeasurable_const.add
        (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
          (hW k).isStronglyPredictable_itoIntegral (hW_cont k) (hG_bi k m))
    exact hE_pred.mul hY_pred
  have hZt_cont : ∀ i : n, ∀ᵐ ω ∂P, Continuous (fun r ↦ (Zt r ω).ofLp i) := by
    intro i
    have hae : ∀ᵐ ω ∂P, ∀ k : ι, ∀ m : n, Continuous (fun r ↦ I k m r ω) :=
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦
        (hW k).ae_continuous_itoIntegral (hW_cont k) (hG_bi k m)
    filter_upwards [hae] with ω hω
    simp_rw [hZt_coord i]
    refine continuous_finsetSum Finset.univ fun m _ ↦ Continuous.mul
      ((hE_cont i m).comp NNReal.continuous_coe)
      (continuous_const.add (continuous_finsetSum Finset.univ fun k _ ↦ hω k m))
  have hZt_lp : ∀ (i : n) (r : ℝ≥0), MemLp (fun ω ↦ (Zt r ω).ofLp i) 2 P := by
    intro i r
    simp_rw [hZt_coord i]
    refine memLp_finsetSum Finset.univ fun m _ ↦ ?_
    exact ((memLp_const _).add (memLp_finsetSum Finset.univ fun k _ ↦
      (hW k).memLp_itoIntegral (hW_cont k) (hG_bi k m) r)).const_mul _
  have hZt_tm_lp : ∀ (i : n) (T : ℝ≥0),
      MemLp (Function.uncurry fun r ω ↦ (Zt r ω).ofLp i) 2 ((timeMeasure T).prod P) := by
    intro i T
    have hI_proc : ∀ k m, IsMultiItoProcess ℱ W P hW (I k m) 0 0
        (fun j s _ ↦ if j = k then G k m s else 0) := fun k m ↦ by
      rw [isMultiItoProcess_iff]
      have hbi0 : BrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) :=
        brownianIntegrable_det_continuous (g := fun _ ↦ 0) continuous_const
      refine ⟨stronglyMeasurable_const, memLp_const 0,
        (hW k).isStronglyPredictable_itoIntegral (hW_cont k) (hG_bi k m),
        (hW k).ae_continuous_itoIntegral (hW_cont k) (hG_bi k m),
        fun r ↦ (hW k).memLp_itoIntegral (hW_cont k) (hG_bi k m) r,
        hbi0, fun j ↦ ?_, fun r ↦ ?_⟩
      · rcases eq_or_ne j k with rfl | hj
        · simpa using hG_bi j m
        · have heq0 : (fun (s : ℝ≥0) (_ : Ω) ↦ if j = k then G k m s else 0) =
              fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) := by ext; simp [hj]
          rw [heq0]; exact hbi0
      · have hzero : ∀ᵐ ω ∂P, ∀ j : {j : ι // j ≠ k},
            (hW j.1).itoIntegral (fun _ _ ↦ (0 : ℝ)) r ω = 0 :=
          ae_all_iff.mpr fun j ↦ ((hW j.1).itoIntegral_zero_indist (hW_cont j.1)).ae_eq_eval r
        filter_upwards [hzero] with ω hω
        have hsum_k : (∑ j : ι, (hW j).itoIntegral (fun s _ ↦ if j = k then G k m s else 0) r ω) =
            (hW k).itoIntegral (fun s _ ↦ G k m s) r ω := by
          calc ∑ j : ι, (hW j).itoIntegral (fun s _ ↦ if j = k then G k m s else 0) r ω
              = ∑ j : ι,
                  (if j = k then (hW k).itoIntegral (fun s _ ↦ G k m s) r ω else 0) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rcases eq_or_ne j k with rfl | hj
                · simp
                · have hfn0 : (fun (s : ℝ≥0) (_ : Ω) ↦ if j = k then G k m s else 0) =
                      fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) := by ext; simp [hj]
                  rw [hfn0]
                  simp only [hj, ↓reduceIte]
                  exact hω ⟨j, hj⟩
            _ = (hW k).itoIntegral (fun s _ ↦ G k m s) r ω := by simp
        simp [I, hsum_k]
    have hI_tm : ∀ k m, MemLp (Function.uncurry (I k m)) 2 ((timeMeasure T).prod P) :=
      fun k m ↦ (hI_proc k m).memLp_timeMeasure hW_cont T
    have hterm_lp : ∀ m : n, MemLp (Function.uncurry fun (r : ℝ≥0) (ω : Ω) ↦
        E r i m * (z.ofLp m + ∑ k : ι, I k m r ω)) 2 ((timeMeasure T).prod P) := by
      intro m
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hE_cont i m).continuousOn : ContinuousOn (fun s : ℝ ↦ E s i m) (Set.Icc 0 T))
      have hinner_lp : MemLp (fun p : ℝ≥0 × Ω ↦ z.ofLp m + ∑ k : ι, I k m p.1 p.2) 2
          ((timeMeasure T).prod P) :=
        (memLp_const _).add (memLp_finsetSum Finset.univ fun k _ ↦ hI_tm k m)
      have hpred_m : IsStronglyPredictable ℱ (fun (r : ℝ≥0) (ω : Ω) ↦
          E r i m * (z.ofLp m + ∑ k : ι, I k m r ω)) := by
        have h1 : IsStronglyPredictable ℱ (fun (r : ℝ≥0) (_ : Ω) ↦ E r i m) := by
          change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ E p.1 i m)
          exact ((hE_cont i m).comp NNReal.continuous_coe).measurable.comp
            ℱ.measurable_fst_predictable |>.stronglyMeasurable
        exact h1.mul (stronglyMeasurable_const.add
          (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
            (hW k).isStronglyPredictable_itoIntegral (hW_cont k) (hG_bi k m)))
      have htm_le : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ≤ T := by
        have htm : ∀ᵐ u : ℝ≥0 ∂(timeMeasure T), u ≤ T := by
          rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2
        exact Measure.quasiMeasurePreserving_fst.ae htm
      refine (hinner_lp.const_mul (max 0 C)).mono
        (hpred_m.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
      filter_upwards [htm_le] with p hp
      change |E p.1 i m * (z.ofLp m + ∑ k : ι, I k m p.1 p.2)| ≤
        |max 0 C * (z.ofLp m + ∑ k : ι, I k m p.1 p.2)|
      rw [abs_mul, abs_mul, abs_of_nonneg (le_max_left 0 C)]
      exact mul_le_mul_of_nonneg_right ((hC p.1 ⟨p.1.coe_nonneg, hp⟩).trans (le_max_right 0 C))
        (abs_nonneg _)
    have hsum_lp := memLp_finsetSum Finset.univ fun m _ ↦ hterm_lp m
    convert hsum_lp using 1
    ext ⟨r, ω⟩; simp [hZt_coord i r ω]
  have hZt_sol : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ A₀) 0 0 (fun k _ _ ↦ B k)
      (fun _ ↦ z) Zt := by
    intro i
    rw [isMultiItoProcess_iff]
    have hdrift_bi : BrownianIntegrable ℱ P (fun s ω ↦ (A₀ *ᵥ (Zt s ω).ofLp) i + (0 : ℝ)) := by
      have hrew : (fun s ω ↦ (A₀ *ᵥ (Zt s ω).ofLp) i + (0 : ℝ)) =
          fun s ω ↦ ∑ j : n, A₀ i j * (Zt s ω).ofLp j := by
        ext s ω; simp [Matrix.mulVec, dotProduct]
      rw [hrew]
      refine ⟨Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (hZt_pred j).const_mul (A₀ i j), fun T ↦ ?_⟩
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
      have hsum_lp := memLp_finsetSum Finset.univ fun j _ ↦ (hZt_tm_lp j T).const_mul (A₀ i j)
      convert hsum_lp using 1
      ext ⟨s, ω⟩; simp
    have hdiff_bi : ∀ k : ι, BrownianIntegrable ℱ P
        (fun s ω ↦ ((0 : ι → ℝ≥0 → Matrix n n ℝ) k s *ᵥ (Zt s ω).ofLp) i + (B k).ofLp i) :=
      fun k ↦ by
        simpa using brownianIntegrable_det_continuous (ℱ := ℱ) (P := P)
          (g := fun _ ↦ (B k).ofLp i) continuous_const
    refine ⟨stronglyMeasurable_const, memLp_const _, hZt_pred i, hZt_cont i, hZt_lp i,
      hdrift_bi, hdiff_bi, fun r ↦ ?_⟩
    have hfub : ∀ (k : ι) (m : n),
        (fun ω ↦ ∫ s in Set.Ioc 0 r, (A₀ * E s) i m * I k m s ω ∂nnvolume) =ᵐ[P]
          fun ω ↦ E r i m * I k m r ω -
            (hW k).itoIntegral (fun (u : ℝ≥0) (_ : Ω) ↦ E u i m * G k m u) r ω := by
      intro k m
      have hw_cont : Continuous (fun s : ℝ ↦ (A₀ * E s) i m) := by
        simp only [Matrix.mul_apply]
        exact continuous_finsetSum Finset.univ fun c _ ↦ continuous_const.mul (hE_cont c m)
      have hw_meas : AEStronglyMeasurable (fun s : ℝ≥0 ↦ (A₀ * E s) i m)
          (nnvolume.restrict (Set.Ioc 0 r)) :=
        (hw_cont.comp NNReal.continuous_coe).aestronglyMeasurable
      have hw_bdd : ∃ C, ∀ s ∈ Set.Ioc 0 r, |(A₀ * E s) i m| ≤ C := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hw_cont.continuousOn : ContinuousOn (fun s : ℝ ↦ (A₀ * E s) i m) (Set.Icc 0 r))
        exact ⟨C, fun s hs ↦ hC s ⟨hs.1.le, hs.2⟩⟩
      have hfub_raw := (hW k).weighted_stochastic_fubini_Ioc_ae_eq (hW_cont k) (hG_bi k m)
        (zero_le : 0 ≤ r) hw_meas hw_bdd
      have hLHS : (fun ω ↦ ∫ s in Set.Ioc 0 r, (A₀ * E s) i m * I k m s ω ∂nnvolume) =ᵐ[P]
          fun ω ↦ ∫ s in Set.Ioc 0 r, (A₀ * E s) i m * (I k m s ω - I k m 0 ω) ∂nnvolume := by
        filter_upwards [(hW k).itoIntegral_zero_ae_eq (hW_cont k) (hG_bi k m)] with ω h0
        have h0' : I k m 0 ω = 0 := h0
        simp [h0']
      let K_base : ℝ≥0 → Ω → ℝ := fun u _ ↦ (E r i m - E u i m) * G k m u
      have hK_base_bi : BrownianIntegrable ℱ P K_base :=
        brownianIntegrable_det_continuous ((continuous_const.sub (hE_cont i m)).mul (hG_cont k m))
      let K_clip : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ r then K_base u ω else 0
      have hK_clip_bi : BrownianIntegrable ℱ P K_clip := hK_base_bi.ite_le_const r
      let F_fub : ℝ≥0 → Ω → ℝ := fun u _ ↦
        (if u ∈ Set.Ioc 0 r then ∫ s in Set.Ioc u r, (A₀ * E s) i m ∂nnvolume else 0) * G k m u
      have hF_fub_eq : F_fub = fun u _ ↦
          (Set.Ioc 0 r).indicator (fun v : ℝ≥0 ↦ (E r i m - E v i m) * G k m v) u := by
        ext u _
        by_cases hu : u ∈ Set.Ioc 0 r
        · have hint_eq : ∫ s in Set.Ioc u r, (A₀ * E s) i m ∂nnvolume = E r i m - E u i m := by
            rw [integral_Ioc_nnvolume_eq_intervalIntegral hu.2 (fun s : ℝ ↦ (A₀ * E s) i m)]
            exact intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun s _ ↦ hasDerivAt_exp_smul_apply A₀ s i m) (hw_cont.intervalIntegrable u r)
          simp only [F_fub, hu, ↓reduceIte, Set.indicator_of_mem, hint_eq]
        · simp only [F_fub, hu, ↓reduceIte, zero_mul]
          exact (Set.indicator_of_notMem hu _).symm
      have hF_fub_pred : IsStronglyPredictable ℱ F_fub := by
        rw [hF_fub_eq]
        change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
          (Set.Ioc 0 r).indicator (fun v : ℝ≥0 ↦ (E r i m - E v i m) * G k m v) p.1)
        have hm_v : Measurable (fun v : ℝ≥0 ↦ (E r i m - E v i m) * G k m v) :=
          (((continuous_const.sub (hE_cont i m)).mul (hG_cont k m)).comp
            NNReal.continuous_coe).measurable
        exact ((hm_v.indicator measurableSet_Ioc).comp
          ℱ.measurable_fst_predictable).stronglyMeasurable
      have hK_ae : ∀ T : ℝ≥0,
          Function.uncurry K_clip =ᵐ[(timeMeasure T).prod P] Function.uncurry F_fub := by
        intro T
        have htm : ∀ᵐ u : ℝ≥0 ∂(timeMeasure T), u ∈ Set.Ioc 0 T := by
          rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
        refine (Measure.quasiMeasurePreserving_fst.ae htm).mono fun p hp ↦ ?_
        rw [hF_fub_eq]
        change (if p.1 ≤ r then (E r i m - E p.1 i m) * G k m p.1 else 0) =
          (Set.Ioc 0 r).indicator (fun v : ℝ≥0 ↦ (E r i m - E v i m) * G k m v) p.1
        by_cases hur : p.1 ≤ r
        · have hu_mem : p.1 ∈ Set.Ioc 0 r := ⟨hp.1, hur⟩
          simp only [hur, ↓reduceIte, Set.indicator_of_mem hu_mem]
        · have hu_not : p.1 ∉ Set.Ioc 0 r := fun hmem ↦ hur hmem.2
          simp only [hur, ↓reduceIte, Set.indicator_of_notMem hu_not]
      have hcongr_ito := ((hW k).itoIntegral_congr_indist (hW_cont k) hK_clip_bi
        hF_fub_pred hK_ae).symm.ae_eq_eval r
      have hstop_ito := ((hW k).itoIntegral_indicator_Iic_indist (hW_cont k) hK_base_bi
        r).ae_eq_eval r
      have hsplit_ito : (hW k).itoIntegral K_base r =ᵐ[P] fun ω ↦
          E r i m * I k m r ω -
            (hW k).itoIntegral (fun (u : ℝ≥0) (_ : Ω) ↦ E u i m * G k m u) r ω := by
        have hK_rew : K_base =
            (fun (u : ℝ≥0) (_ : Ω) ↦ E r i m * G k m u) -
              (fun (u : ℝ≥0) (_ : Ω) ↦ E u i m * G k m u) := by
          ext u ω; simp [K_base, sub_mul]
        have hbi1 : BrownianIntegrable ℱ P (fun (u : ℝ≥0) (_ : Ω) ↦ E r i m * G k m u) :=
          (hG_bi k m).const_mul (E r i m)
        have hbi2 : BrownianIntegrable ℱ P (fun (u : ℝ≥0) (_ : Ω) ↦ E u i m * G k m u) :=
          brownianIntegrable_det_continuous ((hE_cont i m).mul (hG_cont k m))
        rw [hK_rew]
        filter_upwards [(hW k).itoIntegral_sub_indist (hW_cont k) hbi1 hbi2 |>.ae_eq_eval r,
          (hW k).itoIntegral_const_mul_indist (hW_cont k) (hG_bi k m) (E r i m) |>.ae_eq_eval r]
          with ω hsub hcm
        simp only [Pi.sub_apply] at hsub
        rw [hsub, hcm]
      filter_upwards [hLHS, hfub_raw, hcongr_ito, hstop_ito, hsplit_ito] with ω h1 h2 h3 h4 h5
      rw [h1, h2]
      have h3' : (hW k).itoIntegral F_fub r ω = (hW k).itoIntegral K_clip r ω := h3
      rw [h3']
      have h4' : (hW k).itoIntegral K_clip r ω = (hW k).itoIntegral K_base r ω := by
        simpa [K_clip, min_self] using h4
      rw [h4', h5]
    have hae_cont_I : ∀ᵐ ω ∂P, ∀ k : ι, ∀ m : n, Continuous (fun s ↦ I k m s ω) :=
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦
        (hW k).ae_continuous_itoIntegral (hW_cont k) (hG_bi k m)
    have hae_fub : ∀ᵐ ω ∂P, ∀ k : ι, ∀ m : n,
        (∫ s in Set.Ioc 0 r, (A₀ * E s) i m * I k m s ω ∂nnvolume) =
          E r i m * I k m r ω -
            (hW k).itoIntegral (fun (u : ℝ≥0) (_ : Ω) ↦ E u i m * G k m u) r ω :=
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ hfub k m
    have hae_sum_k : ∀ᵐ ω ∂P, ∀ k : ι,
        (∑ m : n, (hW k).itoIntegral (fun (u : ℝ≥0) (_ : Ω) ↦ E u i m * G k m u) r ω) =
          (hW k).itoIntegral (fun (_ : ℝ≥0) (_ : Ω) ↦ (B k).ofLp i) r ω := by
      rw [ae_all_iff]; intro k
      have hbi_m : ∀ m ∈ (Finset.univ : Finset n),
          BrownianIntegrable ℱ P (fun (u : ℝ≥0) (_ : Ω) ↦ E u i m * G k m u) := fun m _ ↦
        brownianIntegrable_det_continuous ((hE_cont i m).mul (hG_cont k m))
      have hsum_fn : (fun (u : ℝ≥0) (_ : Ω) ↦ ∑ m : n, E u i m * G k m u) =
          fun (_ : ℝ≥0) (_ : Ω) ↦ (B k).ofLp i := by
        ext u _
        have hinv : E u * E (-(u : ℝ)) = 1 := by
          rw [← Matrix.exp_add_of_commute _ _
            ((Commute.refl A₀).smul_left (u : ℝ) |>.smul_right (-(u : ℝ))),
            ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
        calc ∑ m : n, E u i m * ((E (-(u : ℝ))).mulVec (B k).ofLp) m
            = ((E u).mulVec ((E (-(u : ℝ))).mulVec (B k).ofLp)) i := by
              simp [Matrix.mulVec, dotProduct]
          _ = ((E u * E (-(u : ℝ))).mulVec (B k).ofLp) i := by rw [Matrix.mulVec_mulVec]
          _ = (B k).ofLp i := by rw [hinv, Matrix.one_mulVec]
      have hsum_ito := itoIntegral_finsetSum_ae (hW k) (hW_cont k) Finset.univ
        (fun m (u : ℝ≥0) (_ : Ω) ↦ E u i m * G k m u) hbi_m r
      rw [hsum_fn] at hsum_ito
      exact hsum_ito.symm
    filter_upwards [hae_cont_I, hae_fub, hae_sum_k] with ω hcont_I hfub_ω hsum_ω
    have hdrift_rew : (fun s : ℝ≥0 ↦ (A₀ *ᵥ (Zt s ω).ofLp) i + (0 : ℝ)) =
        fun s : ℝ≥0 ↦ ∑ m : n, (A₀ * E s) i m * (z.ofLp m + ∑ k : ι, I k m s ω) := by
      ext s
      rw [add_zero]
      simp only [Matrix.mulVec, dotProduct, hZt_coord, Matrix.mul_apply, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 r)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    have hint_term : ∀ m : n, IntegrableOn (fun s : ℝ≥0 ↦
        (A₀ * E s) i m * (z.ofLp m + ∑ k : ι, I k m s ω)) (Set.Ioc 0 r) nnvolume := by
      intro m
      have hc_m : Continuous (fun s : ℝ≥0 ↦
          (A₀ * E s) i m * (z.ofLp m + ∑ k : ι, I k m s ω)) := by
        have h1 : Continuous (fun s : ℝ≥0 ↦ (A₀ * E s) i m) := by
          simp only [Matrix.mul_apply]
          exact continuous_finsetSum Finset.univ fun c _ ↦
            continuous_const.mul ((hE_cont c m).comp NNReal.continuous_coe)
        exact h1.mul (continuous_const.add
          (continuous_finsetSum Finset.univ fun k _ ↦ hcont_I k m))
      have hci : Continuous (fun s : ℝ ↦
          (A₀ * E s.toNNReal) i m * (z.ofLp m + ∑ k : ι, I k m s.toNNReal ω)) :=
        hc_m.comp continuous_real_toNNReal
      rw [IntegrableOn]
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hci.continuousOn : ContinuousOn (fun s : ℝ ↦
          (A₀ * E s.toNNReal) i m * (z.ofLp m + ∑ k : ι, I k m s.toNNReal ω)) (Set.Icc 0 r))
      refine Integrable.of_bound hc_m.aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simpa using hC s ⟨s.coe_nonneg, hs.2⟩
    have hdet_m : ∀ m : n, (∫ s in Set.Ioc 0 r, (A₀ * E s) i m ∂nnvolume) =
        E r i m - (1 : Matrix n n ℝ) i m := fun m ↦ by
      rw [integral_Ioc_nnvolume_eq_intervalIntegral (zero_le : 0 ≤ r)
        (fun s : ℝ ↦ (A₀ * E s) i m)]
      have hw_cont : Continuous (fun s : ℝ ↦ (A₀ * E s) i m) := by
        simp only [Matrix.mul_apply]
        exact continuous_finsetSum Finset.univ fun c _ ↦ continuous_const.mul (hE_cont c m)
      have h0E : E 0 i m = (1 : Matrix n n ℝ) i m := by simp [E]
      rw [← h0E]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_exp_smul_apply A₀ s i m) (hw_cont.intervalIntegrable 0 r)
    simp only [Pi.zero_apply, WithLp.ofLp_zero]
    rw [hdrift_rew, integral_finsetSum Finset.univ fun m _ ↦ hint_term m]
    have hterm_split : ∀ m : n,
        (∫ s in Set.Ioc 0 r, (A₀ * E s) i m * (z.ofLp m + ∑ k : ι, I k m s ω) ∂nnvolume) =
          (E r i m - (1 : Matrix n n ℝ) i m) * z.ofLp m +
            ∑ k : ι, (E r i m * I k m r ω -
              (hW k).itoIntegral (fun (u : ℝ≥0) (_ : Ω) ↦ E u i m * G k m u) r ω) := by
      intro m
      have hc1_nn : Continuous (fun s : ℝ≥0 ↦ (A₀ * E s) i m * z.ofLp m) := by
        simp only [Matrix.mul_apply]
        exact (continuous_finsetSum Finset.univ fun c _ ↦
          continuous_const.mul ((hE_cont c m).comp NNReal.continuous_coe)).mul continuous_const
      have h1 : IntegrableOn (fun s : ℝ≥0 ↦ (A₀ * E s) i m * z.ofLp m) (Set.Ioc 0 r) nnvolume := by
        have hc1 : Continuous (fun s : ℝ ↦ (A₀ * E s.toNNReal) i m * z.ofLp m) :=
          hc1_nn.comp continuous_real_toNNReal
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hc1.continuousOn : ContinuousOn _ (Set.Icc (0 : ℝ) r))
        refine Integrable.of_bound hc1_nn.aestronglyMeasurable C ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        simpa using hC s ⟨s.coe_nonneg, hs.2⟩
      have h2 : ∀ k : ι, IntegrableOn (fun s : ℝ≥0 ↦ (A₀ * E s) i m * I k m s ω)
          (Set.Ioc 0 r) nnvolume := by
        intro k
        have hc2_nn : Continuous (fun s : ℝ≥0 ↦ (A₀ * E s) i m * I k m s ω) := by
          simp only [Matrix.mul_apply]
          exact (continuous_finsetSum Finset.univ fun c _ ↦
            continuous_const.mul ((hE_cont c m).comp NNReal.continuous_coe)).mul (hcont_I k m)
        have hc2 : Continuous (fun s : ℝ ↦ (A₀ * E s.toNNReal) i m * I k m s.toNNReal ω) :=
          hc2_nn.comp continuous_real_toNNReal
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hc2.continuousOn : ContinuousOn _ (Set.Icc (0 : ℝ) r))
        refine Integrable.of_bound hc2_nn.aestronglyMeasurable C ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        simpa using hC s ⟨s.coe_nonneg, hs.2⟩
      have hrew_m : (fun s : ℝ≥0 ↦ (A₀ * E s) i m * (z.ofLp m + ∑ k : ι, I k m s ω)) =
          fun s : ℝ≥0 ↦ (A₀ * E s) i m * z.ofLp m + ∑ k : ι, (A₀ * E s) i m * I k m s ω := by
        ext s; simp only [mul_add, Finset.mul_sum]
      rw [hrew_m, integral_add h1 (integrable_finsetSum Finset.univ fun k _ ↦ h2 k),
        integral_mul_const, hdet_m m, integral_finsetSum Finset.univ fun k _ ↦ h2 k]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ hfub_ω k m
    simp_rw [hterm_split, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsum_1z : (∑ m : n, (E r i m - (1 : Matrix n n ℝ) i m) * z.ofLp m) =
        (∑ m : n, E r i m * z.ofLp m) - z.ofLp i := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      simp [Matrix.one_apply]
    have hsum_swap : (∑ m : n, ∑ k : ι, E r i m * I k m r ω) =
        ∑ m : n, E r i m * ∑ k : ι, I k m r ω :=
      Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
    have hsum_ito_swap : (∑ m : n, ∑ k : ι,
        (hW k).itoIntegral (fun (u : ℝ≥0) (_ : Ω) ↦ E u i m * G k m u) r ω) =
        ∑ k : ι, (hW k).itoIntegral
          (fun s ω ↦ ((0 : ι → ℝ≥0 → Matrix n n ℝ) k s *ᵥ (Zt s ω).ofLp) i + (B k).ofLp i) r ω := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfn_eq : (fun s ω ↦ ((0 : ι → ℝ≥0 → Matrix n n ℝ) k s *ᵥ (Zt s ω).ofLp) i +
          (B k).ofLp i) = fun (_ : ℝ≥0) (_ : Ω) ↦ (B k).ofLp i := by
        ext; simp
      rw [hfn_eq]
      exact hsum_ω k
    rw [hsum_1z, hsum_swap, hsum_ito_swap, hZt_coord i r ω]
    simp_rw [mul_add, Finset.sum_add_distrib]
    simp only [Pi.zero_apply]
    ring
  have hbi0 : BrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) :=
    brownianIntegrable_det_continuous (g := fun _ ↦ 0) continuous_const
  exact ((indist_linearItoSDE_of_isLinearItoSDESolution hW hW_cont measurable_const
    (fun _ i j ↦ ⟨|A₀ i j|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
    (fun _ ↦ hbi0) (fun _ ↦ measurable_const)
    (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩)
    (fun k i ↦ brownianIntegrable_det_continuous (g := fun _ ↦ (B k).ofLp i) continuous_const)
    stronglyMeasurable_const (memLp_const z) EventuallyEq.rfl hZ).ae_eq_eval t).trans
    ((indist_linearItoSDE_of_isLinearItoSDESolution hW hW_cont measurable_const
      (fun _ i j ↦ ⟨|A₀ i j|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
      (fun _ ↦ hbi0) (fun _ ↦ measurable_const)
      (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩)
      (fun k i ↦ brownianIntegrable_det_continuous (g := fun _ ↦ (B k).ofLp i) continuous_const)
      stronglyMeasurable_const (memLp_const z) EventuallyEq.rfl hZt_sol).symm.ae_eq_eval t)

/-- Duhamel variation-of-constants formula for any autonomous linear additive-noise SDE
$dZ_t = A_0 Z_t\,dt + \sum_{k \in \iota} B_k\,dW^{(k)}_t$ starting from $Z_0 = z$:
$$Z_t = e^{t A_0} z + \sum_{k \in \iota} \int_0^t e^{(t - s) A_0} B_k\,dW^{(k)}_s
\quad\text{a.s.}$$ -/
theorem autonomousLinearAdditiveSDE_ae_eq_duhamel {n ι Ω : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (A₀ : Matrix n n ℝ) (B : ι → EuclideanSpace ℝ n) (z : EuclideanSpace ℝ n)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (hZ : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ A₀) 0 0 (fun k _ _ ↦ B k) (fun _ ↦ z) Z)
    (t : ℝ≥0) :
    Z t =ᵐ[P] fun ω ↦ (NormedSpace.exp ((t : ℝ) • A₀)).toEuclideanLin z +
      ∑ k : ι, WithLp.toLp 2 fun i ↦
        (hW k).itoIntegral
          (fun (s : ℝ≥0) (_ : Ω) ↦
            ((NormedSpace.exp (((t : ℝ) - s) • A₀)).mulVec (B k).ofLp) i)
          t ω := by
  classical
  let E : ℝ → Matrix n n ℝ := fun s ↦ NormedSpace.exp (s • A₀)
  let G : ι → n → ℝ → ℝ := fun k m s ↦ ((E (-s)).mulVec (B k).ofLp) m
  have hG_bi : ∀ k m, BrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ G k m s) :=
    fun k m ↦ brownianIntegrable_det_continuous
      (continuous_exp_neg_smul_mulVec_apply A₀ (B k).ofLp m)
  have hfac := autonomousLinearAdditiveSDE_ae_eq_factor hW hW_cont A₀ B z Z hZ t
  have hae_ki : ∀ k : ι, ∀ i : n,
      (fun ω ↦ ∑ m : n, E t i m *
          (hW k).itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦ G k m s) t ω) =ᵐ[P]
        (hW k).itoIntegral
          (fun (s : ℝ≥0) (_ : Ω) ↦ ((E ((t : ℝ) - s)).mulVec (B k).ofLp) i) t := by
    intro k i
    have hcm : ∀ m : n,
        (fun ω ↦ E t i m * (hW k).itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦ G k m s) t ω) =ᵐ[P]
          (hW k).itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦ E t i m * G k m s) t :=
      fun m ↦ ((hW k).itoIntegral_const_mul_indist (hW_cont k) (hG_bi k m)
        (E t i m)).symm.ae_eq_eval t
    have hsum_ae := itoIntegral_finsetSum_ae (hW k) (hW_cont k) Finset.univ
      (fun m (s : ℝ≥0) (_ : Ω) ↦ E t i m * G k m s)
      (fun m _ ↦ (hG_bi k m).const_mul (E t i m)) t
    have hfn_eq : (fun (s : ℝ≥0) (_ : Ω) ↦ ∑ m : n, E t i m * G k m s) =
        fun (s : ℝ≥0) (_ : Ω) ↦ ((E ((t : ℝ) - s)).mulVec (B k).ofLp) i := by
      ext s _
      have hsub : E t * E (-(s : ℝ)) = E ((t : ℝ) - s) := by
        rw [← Matrix.exp_add_of_commute _ _
          ((Commute.refl A₀).smul_left (t : ℝ) |>.smul_right (-(s : ℝ))),
          ← add_smul, ← sub_eq_add_neg]
      calc ∑ m : n, E t i m * ((E (-(s : ℝ))).mulVec (B k).ofLp) m
          = ((E t).mulVec ((E (-(s : ℝ))).mulVec (B k).ofLp)) i := by
            simp [Matrix.mulVec, dotProduct]
        _ = ((E ((t : ℝ) - s)).mulVec (B k).ofLp) i := by
            rw [Matrix.mulVec_mulVec, hsub]
    rw [hfn_eq] at hsum_ae
    filter_upwards [ae_all_iff.mpr hcm, hsum_ae] with ω h1 h2
    exact (Finset.sum_congr rfl fun m _ ↦ h1 m).trans h2.symm
  filter_upwards [hfac, ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hae_ki k)] with ω hω hki
  rw [hω]
  ext i
  simp only [map_add, map_sum, WithLp.ofLp_add, WithLp.ofLp_sum, Finset.sum_apply,
    Pi.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ hki k i

/-- General fixed-time Gaussian transition law for any autonomous linear additive-noise SDE
$dZ_t = A_0 Z_t\,dt + \sum_{k \in \iota} B_k\,dW^{(k)}_t$ starting from $Z_0 = z$. -/
theorem hasLaw_autonomousLinearAdditiveSDE {n ι Ω : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    (A₀ : Matrix n n ℝ) (B : ι → EuclideanSpace ℝ n) (z : EuclideanSpace ℝ n)
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ n)
    (hZ : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ A₀) 0 0 (fun k _ _ ↦ B k) (fun _ ↦ z) Z)
    (t : ℝ≥0) :
    HasLaw (Z t) (multivariateGaussian ((NormedSpace.exp ((t : ℝ) • A₀)).toEuclideanLin z)
      (Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t, ∑ k : ι,
        ((NormedSpace.exp (s • A₀)).mulVec (B k).ofLp) i *
          ((NormedSpace.exp (s • A₀)).mulVec (B k).ofLp) j)) P := by
  classical
  have hW_indep := isFilteredIndepPreBrownian_of_isCrossOrthogonal hW hW_cont hW_orth
  let E : ℝ → Matrix n n ℝ := fun s ↦ NormedSpace.exp (s • A₀)
  let G : ι → n → ℝ → ℝ := fun k m s ↦ ((E (-s)).mulVec (B k).ofLp) m
  have hG_cont : ∀ k m, Continuous (G k m) :=
    fun k m ↦ continuous_exp_neg_smul_mulVec_apply A₀ (B k).ofLp m
  have hG_bi : ∀ k m, BrownianIntegrable ℱ P (fun (s : ℝ≥0) (_ : Ω) ↦ G k m s) :=
    fun k m ↦ brownianIntegrable_det_continuous (hG_cont k m)
  let I : ι → n → ℝ≥0 → Ω → ℝ := fun k m r ω ↦
    (hW k).itoIntegral (fun (s : ℝ≥0) (_ : Ω) ↦ G k m s) r ω
  let Y : ℝ≥0 → Ω → EuclideanSpace ℝ n := fun r ω ↦
    z + ∑ k : ι, WithLp.toLp 2 fun m ↦ I k m r ω
  let Zt : ℝ≥0 → Ω → EuclideanSpace ℝ n := fun r ω ↦ (E r).toEuclideanLin (Y r ω)
  have hZ_eq_Zt : Z t =ᵐ[P] Zt t :=
    autonomousLinearAdditiveSDE_ae_eq_factor hW hW_cont A₀ B z Z hZ t
  let K : Matrix n n ℝ := Matrix.of fun m₁ m₂ ↦
    ∫ s in (0 : ℝ)..t, ∑ k : ι, G k m₁ s * G k m₂ s
  have hK_symm : K.IsSymm := by
    ext m₁ m₂
    simp only [K, Matrix.transpose_apply, Matrix.of_apply]
    exact intervalIntegral.integral_congr fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hK_psd : K.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((Matrix.isHermitian_iff_isSymm).mpr hK_symm) fun v ↦ ?_
    have hint_K : ∀ m₁ m₂, IntervalIntegrable (fun s ↦ ∑ k : ι, G k m₁ s * G k m₂ s) volume 0 t :=
      fun m₁ m₂ ↦ (continuous_finsetSum Finset.univ fun k _ ↦
        (hG_cont k m₁).mul (hG_cont k m₂)).intervalIntegrable 0 t
    simp only [dotProduct, Matrix.mulVec, K, Matrix.of_apply, star_trivial]
    have hinner : ∀ m₁, (∑ m₂, v m₁ * ((∫ s in (0 : ℝ)..t,
        ∑ k : ι, G k m₁ s * G k m₂ s) * v m₂)) =
        ∫ s in (0 : ℝ)..t, ∑ m₂, v m₁ * ((∑ k : ι, G k m₁ s * G k m₂ s) * v m₂) := fun m₁ ↦ by
      simp_rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.integral_finsetSum fun m₂ _ ↦
        ((hint_K m₁ m₂).mul_const _).const_mul _).symm
    have houter : (∑ m₁, ∑ m₂, v m₁ * ((∫ s in (0 : ℝ)..t,
        ∑ k : ι, G k m₁ s * G k m₂ s) * v m₂)) =
        ∫ s in (0 : ℝ)..t, ∑ m₁, ∑ m₂, v m₁ * ((∑ k : ι, G k m₁ s * G k m₂ s) * v m₂) := by
      refine (Finset.sum_congr rfl fun m₁ _ ↦ hinner m₁).trans ?_
      exact (intervalIntegral.integral_finsetSum fun m₁ _ ↦
        (continuous_finsetSum Finset.univ fun m₂ _ ↦ continuous_const.mul
          ((continuous_finsetSum Finset.univ fun k _ ↦
            (hG_cont k m₁).mul (hG_cont k m₂)).mul continuous_const)).intervalIntegrable 0 t).symm
    simp_rw [Finset.mul_sum]
    rw [houter]
    refine intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun s _ ↦ ?_
    have hsq : (∑ m₁, ∑ m₂, v m₁ * ((∑ k : ι, G k m₁ s * G k m₂ s) * v m₂)) =
        ∑ k : ι, (∑ m : n, v m * G k m s) ^ 2 := by
      calc ∑ m₁, ∑ m₂, v m₁ * ((∑ k : ι, G k m₁ s * G k m₂ s) * v m₂)
          = ∑ m₁, ∑ m₂, ∑ k : ι, (v m₁ * G k m₁ s) * (v m₂ * G k m₂ s) := by
            refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : ι, ∑ m₁ : n, ∑ m₂ : n, (v m₁ * G k m₁ s) * (v m₂ * G k m₂ s) :=
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
        _ = ∑ k : ι, (∑ m : n, v m * G k m s) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
            rw [Finset.mul_sum]
    rw [hsq]
    exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hY_meas : Measurable (Y t) :=
    measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦
      (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun m ↦
        ((((hW k).isStronglyPredictable_itoIntegral (hW_cont k) (hG_bi k m)).stronglyAdapted
          t).mono (ℱ.le t)).measurable))
  have hY_law : HasLaw (Y t) (multivariateGaussian z K) P := by
    refine { aemeasurable := hY_meas.aemeasurable, map_eq := ?_ }
    apply Measure.ext_of_charFun
    ext η
    rw [charFun_multivariateGaussian hK_psd η, charFun_apply,
      integral_map hY_meas.aemeasurable (by fun_prop)]
    let H : ι → ℝ≥0 → Ω → ℝ := fun k s _ ↦ ∑ m : n, η.ofLp m * G k m s
    have hH_cont : ∀ k, Continuous (fun s : ℝ ↦ ∑ m : n, η.ofLp m * G k m s) := fun k ↦
      continuous_finsetSum Finset.univ fun m _ ↦ continuous_const.mul (hG_cont k m)
    have hH_bi : ∀ k, BrownianIntegrable ℱ P (H k) :=
      fun k ↦ brownianIntegrable_det_continuous (hH_cont k)
    have hH_loc : ∀ k, LocallyBrownianIntegrable ℱ P (H k) :=
      fun k ↦ (hH_bi k).locallyBrownianIntegrable
    set v_η : ℝ := η.ofLp ⬝ᵥ K.mulVec η.ofLp
    have hQV : ∀ ω, multiItoQuadVar H t ω = v_η := by
      intro ω
      simp only [multiItoQuadVar_apply, itoQuadVar_apply]
      have hterm : ∀ k : ι, (∫ s in Set.Ioc 0 t, (H k s ω) ^ 2 ∂nnvolume) =
          ∫ s in (0 : ℝ)..t, (∑ m : n, η.ofLp m * G k m s) ^ 2 := fun k ↦
        integral_Ioc_nnvolume_eq_intervalIntegral (zero_le : 0 ≤ t)
          (fun s : ℝ ↦ (∑ m : n, η.ofLp m * G k m s) ^ 2)
      simp_rw [hterm]
      have hsum_int : (∑ k : ι, ∫ s in (0 : ℝ)..t, (∑ m : n, η.ofLp m * G k m s) ^ 2) =
          ∫ s in (0 : ℝ)..t, ∑ k : ι, (∑ m : n, η.ofLp m * G k m s) ^ 2 :=
        (intervalIntegral.integral_finsetSum
          (f := fun k s ↦ (∑ m : n, η.ofLp m * G k m s) ^ 2)
          fun k _ ↦ ((hH_cont k).pow 2).intervalIntegrable 0 t).symm
      rw [hsum_int]
      have hint_K : ∀ m₁ m₂, IntervalIntegrable (fun s ↦ ∑ k : ι, G k m₁ s * G k m₂ s) volume 0 t :=
        fun m₁ m₂ ↦ (continuous_finsetSum Finset.univ fun k _ ↦
          (hG_cont k m₁).mul (hG_cont k m₂)).intervalIntegrable 0 t
      simp only [v_η, dotProduct, Matrix.mulVec, K, Matrix.of_apply]
      have hinner : ∀ m₁, (∑ m₂, η.ofLp m₁ * ((∫ s in (0 : ℝ)..t,
          ∑ k : ι, G k m₁ s * G k m₂ s) * η.ofLp m₂)) =
          ∫ s in (0 : ℝ)..t, ∑ m₂, η.ofLp m₁ * ((∑ k : ι, G k m₁ s * G k m₂ s) * η.ofLp m₂) :=
        fun m₁ ↦ by
          simp_rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
          exact (intervalIntegral.integral_finsetSum fun m₂ _ ↦
            ((hint_K m₁ m₂).mul_const _).const_mul _).symm
      have houter : (∑ m₁, ∑ m₂, η.ofLp m₁ * ((∫ s in (0 : ℝ)..t,
          ∑ k : ι, G k m₁ s * G k m₂ s) * η.ofLp m₂)) =
          ∫ s in (0 : ℝ)..t,
            ∑ m₁, ∑ m₂, η.ofLp m₁ * ((∑ k : ι, G k m₁ s * G k m₂ s) * η.ofLp m₂) := by
        refine (Finset.sum_congr rfl fun m₁ _ ↦ hinner m₁).trans ?_
        exact (intervalIntegral.integral_finsetSum fun m₁ _ ↦
          (continuous_finsetSum Finset.univ fun m₂ _ ↦ continuous_const.mul
            ((continuous_finsetSum Finset.univ fun k _ ↦
              (hG_cont k m₁).mul (hG_cont k m₂)).mul continuous_const)).intervalIntegrable 0 t).symm
      simp_rw [Finset.mul_sum]
      rw [houter]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      calc ∑ k : ι, (∑ m : n, η.ofLp m * G k m s) ^ 2
          = ∑ k : ι, ∑ m₁ : n, ∑ m₂ : n, (η.ofLp m₁ * G k m₁ s) * (η.ofLp m₂ * G k m₂ s) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
            rw [Finset.mul_sum]
        _ = ∑ m₁ : n, ∑ m₂ : n, ∑ k : ι, (η.ofLp m₁ * G k m₁ s) * (η.ofLp m₂ * G k m₂ s) :=
            Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
        _ = ∑ m₁ : n, ∑ m₂ : n, η.ofLp m₁ * ((∑ k : ι, G k m₁ s * G k m₂ s) * η.ofLp m₂) := by
            refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hexp_mart := (hW_indep.integral_cexp_multiLocalItoIntegral_add_half_quadVar_eq_one hW_cont
      hH_loc t (M := v_η) (.of_forall fun ω ↦ le_of_eq (hQV ω)) 1).2
    have hae_inner : (fun ω ↦ ⟪Y t ω, η⟫) =ᵐ[P]
        fun ω ↦ ⟪z, η⟫ + multiLocalItoIntegral hW_indep H t ω := by
      have hae_k : ∀ k : ι, (fun ω ↦ ∑ m : n, η.ofLp m * I k m t ω) =ᵐ[P]
          fun ω ↦ (hW k).localItoIntegral (H k) t ω := by
        intro k
        have hcm : ∀ m : n, (fun ω ↦ η.ofLp m * I k m t ω) =ᵐ[P]
            fun ω ↦ (hW k).itoIntegral (fun s _ ↦ η.ofLp m * G k m s) t ω := fun m ↦
          ((hW k).itoIntegral_const_mul_indist (hW_cont k) (hG_bi k m) (η.ofLp m)).symm.ae_eq_eval
            t
        have hsum_ae := itoIntegral_finsetSum_ae (hW k) (hW_cont k) Finset.univ
          (fun m s _ ↦ η.ofLp m * G k m s) (fun m _ ↦ (hG_bi k m).const_mul (η.ofLp m)) t
        have hloc := ((hW k).localItoIntegral_eq_itoIntegral_indist (hW_cont k)
          (hH_bi k)).ae_eq_eval t
        filter_upwards [ae_all_iff.mpr hcm, hsum_ae, hloc] with ω h1 h2 h3
        change (∑ m : n, η.ofLp m * I k m t ω) = (hW k).localItoIntegral (H k) t ω
        simp_rw [h1]
        exact h2.symm.trans h3.symm
      filter_upwards [ae_all_iff.mpr hae_k] with ω hω
      simp only [Y, inner_add_left, multiLocalItoIntegral_apply]
      congr 1
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, WithLp.ofLp_sum,
        Finset.sum_apply]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ hω k
    have hcongr_cexp : (fun ω ↦ Complex.exp (⟪Y t ω, η⟫ * Complex.I)) =ᵐ[P]
        fun ω ↦ Complex.exp (⟪z, η⟫ * Complex.I - (v_η : ℂ) / 2) *
          Complex.exp (Complex.I * 1 * (multiLocalItoIntegral hW_indep H t ω : ℂ) +
            (1 ^ 2 / 2 : ℂ) * (v_η : ℂ)) := by
      filter_upwards [hae_inner] with ω hω
      rw [hω, Complex.ofReal_add, ← Complex.exp_add]
      congr 1; ring
    rw [integral_congr_ae hcongr_cexp, integral_const_mul]
    have hexp_mart' : ∫ ω, Complex.exp (Complex.I * 1 * (multiLocalItoIntegral hW_indep H t ω : ℂ) +
        (1 ^ 2 / 2 : ℂ) * (v_η : ℂ)) ∂P = 1 := by
      simpa only [Complex.ofReal_one, hQV] using hexp_mart
    rw [hexp_mart', mul_one, real_inner_comm η z]
  have hZt_law : HasLaw (Zt t)
      (multivariateGaussian ((E t).toEuclideanLin z) (E t * K * (E t)ᵀ)) P := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian z hK_psd (E t) 0
    simp only [add_zero] at hmap
    have hEt_meas : Measurable (E t).toEuclideanLin :=
      (E t).toEuclideanLin.continuous_of_finiteDimensional.measurable
    refine { aemeasurable := (hEt_meas.comp hY_meas).aemeasurable, map_eq := ?_ }
    change Measure.map ((E t).toEuclideanLin ∘ Y t) P = _
    rw [← Measure.map_map hEt_meas hY_meas, hY_law.map_eq, hmap]
  have hcov_eq : E t * K * (E t)ᵀ = Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t, ∑ k : ι,
      ((NormedSpace.exp (s • A₀)).mulVec (B k).ofLp) i *
        ((NormedSpace.exp (s • A₀)).mulVec (B k).ofLp) j := by
    ext i j
    have hint_K : ∀ m₁ m₂, IntervalIntegrable (fun s ↦ ∑ k : ι, G k m₁ s * G k m₂ s) volume 0 t :=
      fun m₁ m₂ ↦ (continuous_finsetSum Finset.univ fun k _ ↦
        (hG_cont k m₁).mul (hG_cont k m₂)).intervalIntegrable 0 t
    simp only [Matrix.mul_apply, Matrix.transpose_apply, K, Matrix.of_apply]
    have hinner : (∑ m₂, (∑ a, E t i a * ((∫ s in (0 : ℝ)..t,
        ∑ k : ι, G k a s * G k m₂ s) * E t j m₂))) =
        ∫ s in (0 : ℝ)..t, ∑ m₂, ∑ a, E t i a * ((∑ k : ι, G k a s * G k m₂ s) * E t j m₂) := by
      have hinner2 : ∀ m₂, (∑ a, E t i a * ((∫ s in (0 : ℝ)..t,
          ∑ k : ι, G k a s * G k m₂ s) * E t j m₂)) =
          ∫ s in (0 : ℝ)..t, ∑ a, E t i a * ((∑ k : ι, G k a s * G k m₂ s) * E t j m₂) :=
        fun m₂ ↦ by
          simp_rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
          exact (intervalIntegral.integral_finsetSum fun a _ ↦
            ((hint_K a m₂).mul_const _).const_mul _).symm
      refine (Finset.sum_congr rfl fun m₂ _ ↦ hinner2 m₂).trans ?_
      exact (intervalIntegral.integral_finsetSum fun m₂ _ ↦
        (continuous_finsetSum Finset.univ fun a _ ↦ continuous_const.mul
          ((continuous_finsetSum Finset.univ fun k _ ↦
            (hG_cont k a).mul (hG_cont k m₂)).mul continuous_const)).intervalIntegrable 0 t).symm
    have hL_int : (∑ x, (∑ x_1, E t i x_1 * ∫ s in (0 : ℝ)..t, ∑ k : ι, G k x_1 s * G k x s) *
        E t j x) =
        ∫ s in (0 : ℝ)..t, ∑ k : ι,
          ((E (t - s)).mulVec (B k).ofLp) i * ((E (t - s)).mulVec (B k).ofLp) j := by
      have hrew_sum : (∑ x, (∑ x_1, E t i x_1 * ∫ s in (0 : ℝ)..t, ∑ k : ι, G k x_1 s * G k x s) *
          E t j x) =
          ∑ x, ∑ x_1, E t i x_1 * ((∫ s in (0 : ℝ)..t, ∑ k : ι, G k x_1 s * G k x s) * E t j x) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x_1 _ ↦ mul_assoc _ _ _
      rw [hrew_sum, hinner]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hE_sub : E t * E (-s) = E (t - s) := by
        rw [← Matrix.exp_add_of_commute _ _
          ((Commute.refl A₀).smul_left (t : ℝ) |>.smul_right (-s)), ← add_smul, ← sub_eq_add_neg]
      calc ∑ m₂, ∑ a, E t i a * ((∑ k : ι, G k a s * G k m₂ s) * E t j m₂)
          = ∑ m₂, ∑ a, ∑ k : ι, (E t i a * G k a s) * (E t j m₂ * G k m₂ s) := by
            refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k : ι, ∑ a, ∑ m₂, (E t i a * G k a s) * (E t j m₂ * G k m₂ s) :=
            ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
              (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)
        _ = ∑ k : ι, (∑ a, E t i a * G k a s) * (∑ m₂, E t j m₂ * G k m₂ s) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
        _ = ∑ k : ι, ((E (t - s)).mulVec (B k).ofLp) i * ((E (t - s)).mulVec (B k).ofLp) j := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have h1 : (∑ a, E t i a * G k a s) = ((E (t - s)).mulVec (B k).ofLp) i := by
              calc (∑ a, E t i a * ((E (-s)).mulVec (B k).ofLp) a)
                  = ((E t).mulVec ((E (-s)).mulVec (B k).ofLp)) i := by
                    simp [Matrix.mulVec, dotProduct]
                _ = ((E (t - s)).mulVec (B k).ofLp) i := by rw [Matrix.mulVec_mulVec, hE_sub]
            have h2 : (∑ m₂, E t j m₂ * G k m₂ s) = ((E (t - s)).mulVec (B k).ofLp) j := by
              calc (∑ m₂, E t j m₂ * ((E (-s)).mulVec (B k).ofLp) m₂)
                  = ((E t).mulVec ((E (-s)).mulVec (B k).ofLp)) j := by
                    simp [Matrix.mulVec, dotProduct]
                _ = ((E (t - s)).mulVec (B k).ofLp) j := by rw [Matrix.mulVec_mulVec, hE_sub]
            rw [h1, h2]
    rw [hL_int]
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (t : ℝ))
      (fun u : ℝ ↦ ∑ k : ι, ((E u).mulVec (B k).ofLp) i * ((E u).mulVec (B k).ofLp) j) (t : ℝ)
    simpa only [sub_self, sub_zero] using hcomp
  rw [hcov_eq] at hZt_law
  exact hZt_law.congr hZ_eq_Zt

/-- Canonical strong solution $Z_t$ of the quadratic kinetic Langevin SDE starting from $z$ on
`CanonicalWienerSpace (Fin d ⊕ Fin d)`. -/
@[expose] def kineticLangevinSol (d : ℕ) (α γ : ℝ) (z : PhaseSpace d) :
    ℝ≥0 → CanonicalWienerSpace (Fin d ⊕ Fin d) → PhaseSpace d :=
  linearItoSDE (canonicalWienerFiltration (Fin d ⊕ Fin d)) canonicalWienerCoord
    (canonicalProductWienerMeasure (Fin d ⊕ Fin d))
    (fun k ↦ (isFilteredIndepPreBrownian_canonicalWienerCoord
      (Fin d ⊕ Fin d)).coord_isFilteredPreBrownianReal k)
    (fun _ ↦ quadDriftMatrix d α γ) 0 0 (fun k _ _ ↦ quadDiffCol d γ k) (fun _ ↦ z)

/-- `kineticLangevinSol d α γ z` solves the quadratic kinetic Langevin linear Itô SDE. -/
theorem isLinearItoSDESolution_kineticLangevinSol (d : ℕ) (α γ : ℝ) (z : PhaseSpace d) :
    IsLinearItoSDESolution (canonicalWienerFiltration (Fin d ⊕ Fin d)) canonicalWienerCoord
      (canonicalProductWienerMeasure (Fin d ⊕ Fin d))
      (fun k ↦ (isFilteredIndepPreBrownian_canonicalWienerCoord
        (Fin d ⊕ Fin d)).coord_isFilteredPreBrownianReal k)
      (fun _ ↦ quadDriftMatrix d α γ) 0 0 (fun k _ _ ↦ quadDiffCol d γ k) (fun _ ↦ z)
      (kineticLangevinSol d α γ z) :=
  isLinearItoSDESolution_linearItoSDE
    (fun k ↦ (isFilteredIndepPreBrownian_canonicalWienerCoord
      (Fin d ⊕ Fin d)).coord_isFilteredPreBrownianReal k)
    (fun k ↦ .of_forall fun ω ↦ continuous_canonicalWienerCoord k ω)
    measurable_const
    (fun _ i j ↦ ⟨|quadDriftMatrix d α γ i j|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩)
    (fun _ ↦ brownianIntegrable_det_continuous (g := fun _ ↦ 0) continuous_const)
    (fun _ ↦ measurable_const)
    (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩)
    (fun k i ↦ brownianIntegrable_det_continuous
      (g := fun _ ↦ (quadDiffCol d γ k).ofLp i) continuous_const)
    stronglyMeasurable_const (memLp_const z)

/-- Every strong solution $Z$ of the quadratic kinetic Langevin SDE starting from $z$ has marginal
law $Z_t \sim \mathcal{N}(e^{tA} z, \Sigma_t)$ at every time $t \ge 0$. -/
theorem hasLaw_kineticLangevin_eval {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : (Fin d ⊕ Fin d) → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    (α γ : ℝ) (z : PhaseSpace d) (Z : ℝ≥0 → Ω → PhaseSpace d)
    (hZ : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ quadDriftMatrix d α γ) 0 0
      (fun k _ _ ↦ quadDiffCol d γ k) (fun _ ↦ z) Z)
    (t : ℝ≥0) :
    HasLaw (Z t) (multivariateGaussian
      ((kineticTransitionMatrix d α γ t).toEuclideanLin z)
      (kineticCovMatrix d α γ t)) P := by
  have hlaw := hasLaw_autonomousLinearAdditiveSDE hW hW_cont hW_orth
    (quadDriftMatrix d α γ) (quadDiffCol d γ) z Z hZ t
  have hcov : (Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t, ∑ k : Fin d ⊕ Fin d,
      ((NormedSpace.exp (s • quadDriftMatrix d α γ)).mulVec (quadDiffCol d γ k).ofLp) i *
        ((NormedSpace.exp (s • quadDriftMatrix d α γ)).mulVec (quadDiffCol d γ k).ofLp) j) =
      kineticCovMatrix d α γ t := by
    ext i j
    rw [Matrix.of_apply, kineticCovMatrix_apply]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact sum_quadDiffCol_mul_eq d γ (kineticTransitionMatrix d α γ s) i j
  rwa [hcov] at hlaw

/-- The canonical solution `kineticLangevinSol d α γ z t` has law
$\mathcal{N}(e^{tA} z, \Sigma_t)$ at every time $t \ge 0$. -/
theorem hasLaw_kineticLangevinSol_eval (d : ℕ) (α γ : ℝ) (z : PhaseSpace d) (t : ℝ≥0) :
    HasLaw (kineticLangevinSol d α γ z t) (multivariateGaussian
      ((kineticTransitionMatrix d α γ t).toEuclideanLin z)
      (kineticCovMatrix d α γ t)) (canonicalProductWienerMeasure (Fin d ⊕ Fin d)) :=
  hasLaw_kineticLangevin_eval
    (fun k ↦ (isFilteredIndepPreBrownian_canonicalWienerCoord
      (Fin d ⊕ Fin d)).coord_isFilteredPreBrownianReal k)
    (fun k ↦ .of_forall fun ω ↦ continuous_canonicalWienerCoord k ω)
    (isCrossOrthogonalBrownian_canonicalWienerCoord (Fin d ⊕ Fin d))
    α γ z (kineticLangevinSol d α γ z) (isLinearItoSDESolution_kineticLangevinSol d α γ z) t

end Papers.arxiv_2605_31088
