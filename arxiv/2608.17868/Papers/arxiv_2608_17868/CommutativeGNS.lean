module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hridoyananda Saikia, "Choquet-Type
   Relations and a State Space Level Amendment of Arveson's Hyperrigidity Conjecture",
   arXiv:2608.17868, https://arxiv.org/abs/2608.17868. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.ContinuousSqrt
public import Mathlib.Topology.ContinuousMap.Ordered
public import Papers.arxiv_2608_17868.DilationOrder
public import Papers.arxiv_2608_17868.StrongDilation
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import PaperLib.Analysis.CStarAlgebra.Stinespring
import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
import PaperLib.Analysis.VonNeumannAlgebra.ProjectionGeneration
import PaperLib.Probability.Martingale.PartitionDisintegration
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Riesz–Markov–Kakutani Correspondence and GNS Representation for $C(X, \mathbb{C})$

This module formalizes the identification of states on $C(X, \mathbb{C})$ with regular Borel
probability measures via the Riesz–Markov–Kakutani theorem, the GNS representation of a probability
measure on $L^2(X, \mu)$ by multiplication operators, the bicommutant characterization
$\pi_\mu(C(X))'' = \{M_g : g \in L^\infty(X, \mu)\}$, and the resulting $L^\infty$-valued UCP
reformulation of the strong dilation relation from Sections 2.3 and 5.2 of Hridoyananda Saikia,
"Choquet-Type Relations and a State Space Level Amendment of Arveson's Hyperrigidity Conjecture"
(`arXiv:2608.17868`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_17868.measureState`,
  `Papers.arxiv_2608_17868.measureState_def`,
  `Papers.arxiv_2608_17868.measureState_apply`,
  `Papers.arxiv_2608_17868.exists_regular_isProbabilityMeasure_measureState_eq`,
  `Papers.arxiv_2608_17868.measureState_injective`: Riesz–Markov–Kakutani bijection between
  `TauCeti.stateSpace C(X, ℂ)` and regular Borel probability measures on compact Hausdorff `X`.
- `Papers.arxiv_2608_17868.continuousMapToLpInfty`,
  `Papers.arxiv_2608_17868.multRep`,
  `Papers.arxiv_2608_17868.multRep_def`,
  `Papers.arxiv_2608_17868.multRep_apply`,
  `Papers.arxiv_2608_17868.multCyclicVec`,
  `Papers.arxiv_2608_17868.multRepGnsEquiv`: multiplication representation of `C(X, ℂ)` on
  `Lp ℂ 2 μ` and its unitary equivalence with the GNS representation of `measureState μ`.
- `Papers.arxiv_2608_17868.mem_vonNeumannAlgebra_multRep_iff`: characterization of the
  bicommutant `(multRep μ).toNonUnitalStarAlgHom.vonNeumannAlgebra` as the algebra of
  multiplication operators `MeasureTheory.Lp.multiplicationOperator g` for `g : Lp ℂ ∞ μ`.
- `Papers.arxiv_2608_17868.strongDilationLe_measureState_iff_exists_ucp_linfty`: reformulation of
  `StrongDilationLe S (measureState μ) (measureState ν)` in terms of UCP maps
  `C(X, ℂ) →CP Lp ℂ ∞ μ`.

## Source correspondence

- `main.tex` ( and ):
  - Riesz–Markov–Kakutani state correspondence: `measureState`,
    `exists_regular_isProbabilityMeasure_measureState_eq`, `measureState_injective`.
  - GNS representation on $L^2(X, \mu)$ and bicommutant $= L^\infty(X, \mu)$: `multRep`,
    `multCyclicVec`, `multRepGnsEquiv`, `mem_vonNeumannAlgebra_multRep_iff`,
    `strongDilationLe_measureState_iff_exists_ucp_linfty`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory MeasurableSpace Set TopologicalSpace
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2608_17868

section ContinuousMapDecomposition

variable {X : Type*} [TopologicalSpace X]

private def realPartContinuousMap (f : C(X, ℂ)) : C(X, ℝ) where
  toFun x := (f x).re
  continuous_toFun := Complex.continuous_re.comp f.continuous

private def imagPartContinuousMap (f : C(X, ℂ)) : C(X, ℝ) where
  toFun x := (f x).im
  continuous_toFun := Complex.continuous_im.comp f.continuous

private def ofRealContinuousMap (h : C(X, ℝ)) : C(X, ℂ) where
  toFun x := (h x : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp h.continuous

private lemma ofRealContinuousMap_one : ofRealContinuousMap (1 : C(X, ℝ)) = (1 : C(X, ℂ)) := by
  ext x
  exact Complex.ofReal_one

private lemma ofRealContinuousMap_nonneg {h : C(X, ℝ)} (hh : 0 ≤ h) :
    (0 : C(X, ℂ)) ≤ ofRealContinuousMap h :=
  ContinuousMap.le_def.mpr fun x ↦ Complex.nonneg_iff.mpr ⟨ContinuousMap.le_def.mp hh x, rfl⟩

private lemma star_ofRealContinuousMap (h : C(X, ℝ)) :
    star (ofRealContinuousMap h) = ofRealContinuousMap h := by
  ext x
  exact Complex.conj_ofReal (h x)

private lemma eq_ofReal_add_I_smul_ofReal (f : C(X, ℂ)) :
    f = ofRealContinuousMap (realPartContinuousMap f) +
      Complex.I • ofRealContinuousMap (imagPartContinuousMap f) := by
  ext x
  change f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)
  simpa [mul_comm] using (Complex.re_add_im (f x)).symm

end ContinuousMapDecomposition

/-! ### Riesz–Markov–Kakutani Correspondence for `C(X, ℂ)` -/

section RieszMarkovStates

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

lemma integrable_continuousMap_complex (μ : Measure X) [IsFiniteMeasure μ]
    (f : C(X, ℂ)) : Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The continuous linear functional on `C(X, ℂ)` induced by integration against a Borel
probability measure `μ`. -/
@[expose] noncomputable def measureStrongDual (μ : Measure X) [IsProbabilityMeasure μ] :
    StrongDual ℂ C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f : C(X, ℂ) ↦ ∫ x, f x ∂μ
      map_add' := fun f g ↦ by
        change ∫ x, (f x + g x) ∂μ = (∫ x, f x ∂μ) + ∫ x, g x ∂μ
        exact integral_add (integrable_continuousMap_complex μ f)
          (integrable_continuousMap_complex μ g)
      map_smul' := fun c f ↦ by
        change ∫ x, c • f x ∂μ = c • ∫ x, f x ∂μ
        exact integral_smul c (fun x ↦ f x) }
    1
    fun f ↦ by
      rw [one_mul]
      calc ‖∫ x, f x ∂μ‖ ≤ ‖f‖ * μ.real Set.univ :=
            norm_integral_le_of_norm_le_const
              (Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm f x)
        _ = ‖f‖ := by simp

/-- The state on `C(X, ℂ)` induced by integration against a Borel probability measure `μ` on a
compact space `X`. -/
@[expose] noncomputable def measureState (μ : Measure X) [IsProbabilityMeasure μ] :
    TauCeti.stateSpace C(X, ℂ) := by
  refine ⟨StrongDual.toWeakDual (measureStrongDual μ), ?_⟩
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun f hf ↦ ?_, ?_⟩
  · change 0 ≤ ∫ x, f x ∂μ
    rw [Complex.nonneg_iff]
    have hint := integrable_continuousMap_complex μ f
    have hre : 0 ≤ (∫ x, f x ∂μ).re := by
      rw [← RCLike.re_eq_complex_re, ← integral_re hint]
      exact integral_nonneg fun x ↦
        (Complex.nonneg_iff.mp (ContinuousMap.le_def.mp hf x)).1
    have him : 0 = (∫ x, f x ∂μ).im := by
      rw [← RCLike.im_eq_complex_im, ← integral_im hint]
      symm
      exact integral_eq_zero_of_ae (Eventually.of_forall fun x ↦
        (Complex.nonneg_iff.mp (ContinuousMap.le_def.mp hf x)).2.symm)
    exact ⟨hre, him⟩
  · change ∫ x, (1 : ℂ) ∂μ = 1
    simp

/-- Definitional unfolding of `measureState`. -/
theorem measureState_def (μ : Measure X) [IsProbabilityMeasure μ] :
    measureState μ = ⟨StrongDual.toWeakDual (measureStrongDual μ), (measureState μ).2⟩ :=
  rfl

/-- Evaluation formula for `measureState`. -/
@[simp, grind =]
theorem measureState_apply (μ : Measure X) [IsProbabilityMeasure μ] (f : C(X, ℂ)) :
    (measureState μ).1 f = ∫ x, f x ∂μ :=
  rfl

/-- **Riesz–Markov–Kakutani representation for states on `C(X, ℂ)`**: every state `φ` on `C(X, ℂ)`
over a compact Hausdorff Borel space `X` is represented by a regular Borel probability measure. -/
theorem exists_regular_isProbabilityMeasure_measureState_eq [T2Space X]
    (φ : TauCeti.stateSpace C(X, ℂ)) :
    ∃ (μ : Measure X) (_ : IsProbabilityMeasure μ), μ.Regular ∧ measureState μ = φ := by
  let L : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h ↦ (φ.1 (ofRealContinuousMap h)).re
      map_add' := fun h₁ h₂ ↦ by
        have hadd : ofRealContinuousMap (h₁ + h₂) =
            ofRealContinuousMap h₁ + ofRealContinuousMap h₂ := by
          ext x; exact Complex.ofReal_add (h₁ x) (h₂ x)
        rw [hadd, map_add, Complex.add_re]
      map_smul' := fun c h ↦ by
        have hsmul : ofRealContinuousMap (c • h) = (c : ℂ) • ofRealContinuousMap h := by
          ext x; exact Complex.ofReal_mul c (h x)
        rw [hsmul, map_smul, smul_eq_mul, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul] }
  have hL1 : L 1 = 1 := by
    change (φ.1 (ofRealContinuousMap 1)).re = 1
    rw [ofRealContinuousMap_one, TauCeti.map_one_of_mem_stateSpace φ.2, Complex.one_re]
  have hL_nonneg : ∀ h : C(X, ℝ), 0 ≤ h → 0 ≤ L h := fun h hh ↦
    (Complex.nonneg_iff.mp
      (TauCeti.map_nonneg_of_mem_stateSpace φ.2 (ofRealContinuousMap_nonneg hh))).1
  obtain ⟨μ, hprob, hreg, hμ⟩ :=
    LinearMap.exists_isProbabilityMeasure_integral_eq_div L (by simp [hL1]) hL_nonneg
  refine ⟨μ, hprob, hreg, Subtype.ext (DFunLike.ext _ _ fun f ↦ ?_)⟩
  have hφ_ofReal : ∀ h : C(X, ℝ), ((∫ x, h x ∂μ : ℝ) : ℂ) = φ.1 (ofRealContinuousMap h) := by
    intro h
    have hint_eq : ∫ x, h x ∂μ = (φ.1 (ofRealContinuousMap h)).re := by
      rw [hμ h, hL1, div_one]
      rfl
    have hstar :=
      map_star (TauCeti.stateToPositiveLinearMap φ.1 φ.2) (ofRealContinuousMap h)
    rw [star_ofRealContinuousMap] at hstar
    have him0 : (φ.1 (ofRealContinuousMap h)).im = 0 := by
      have him_eq := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at him_eq
      change (φ.1 (ofRealContinuousMap h)).im = -(φ.1 (ofRealContinuousMap h)).im at him_eq
      linarith
    rw [hint_eq]
    apply Complex.ext
    · simp
    · simp [him0]
  have hint_ofReal : ∀ h : C(X, ℝ), ∫ x, (h x : ℂ) ∂μ = ((∫ x, h x ∂μ : ℝ) : ℂ) := fun h ↦ by
    exact integral_ofReal (f := fun x ↦ h x)
  rw [measureState_apply, eq_ofReal_add_I_smul_ofReal f]
  have h1 : ofRealContinuousMap (realPartContinuousMap f) +
      Complex.I • ofRealContinuousMap (imagPartContinuousMap f) =
      ⟨fun x ↦ ((realPartContinuousMap f x : ℂ) +
        Complex.I * (imagPartContinuousMap f x : ℂ)), by fun_prop⟩ := rfl
  rw [h1]
  change ∫ x, ((realPartContinuousMap f x : ℂ) +
      Complex.I * (imagPartContinuousMap f x : ℂ)) ∂μ =
    φ.1 (ofRealContinuousMap (realPartContinuousMap f) +
      Complex.I • ofRealContinuousMap (imagPartContinuousMap f))
  have hint1 : Integrable (fun x : X ↦ (realPartContinuousMap f x : ℂ)) μ :=
    integrable_continuousMap_complex μ (ofRealContinuousMap (realPartContinuousMap f))
  have hint2 : Integrable (fun x : X ↦ Complex.I * (imagPartContinuousMap f x : ℂ)) μ :=
    (integrable_continuousMap_complex μ (ofRealContinuousMap (imagPartContinuousMap f))).const_mul
      Complex.I
  rw [integral_add hint1 hint2, integral_const_mul, hint_ofReal, hint_ofReal,
    hφ_ofReal, hφ_ofReal, map_add, map_smul, smul_eq_mul]

/-- **Uniqueness in the Riesz–Markov–Kakutani correspondence**: two regular Borel probability
measures on a compact Hausdorff space inducing the same state on `C(X, ℂ)` are equal. -/
theorem measureState_injective [T2Space X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.Regular] [ν.Regular]
    (h : measureState μ = measureState ν) : μ = ν := by
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have heq := congrArg (fun ψ : TauCeti.stateSpace C(X, ℂ) ↦
    (ψ.1 (ofRealContinuousMap f.toContinuousMap)).re) h
  have hint : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ],
      ((measureState ρ).1 (ofRealContinuousMap f.toContinuousMap)).re = ∫ x, f x ∂ρ := by
    intro ρ _
    rw [measureState_apply]
    have hint_f : ∫ x, (f x : ℂ) ∂ρ = ((∫ x, f x ∂ρ : ℝ) : ℂ) :=
      integral_ofReal (f := fun x ↦ f x)
    change (∫ x, (f x : ℂ) ∂ρ).re = ∫ x, f x ∂ρ
    rw [hint_f, Complex.ofReal_re]
  rw [hint μ, hint ν] at heq
  exact heq

end RieszMarkovStates

/-! ### GNS Representation on `L²(X, μ)` and Bicommutant Characterization -/

section MultiplicationGNS

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Canonical embedding of a continuous complex function `f : C(X, ℂ)` on a compact space into
`Lp ℂ ∞ μ`. -/
noncomputable def continuousMapToLpInfty (μ : Measure X) (f : C(X, ℂ)) : Lp ℂ ∞ μ :=
  (ProbabilityTheory.memLp_top_of_continuous μ f.continuous).toLp f

/-- Almost-everywhere evaluation of `continuousMapToLpInfty`. -/
theorem continuousMapToLpInfty_ae (μ : Measure X) (f : C(X, ℂ)) :
    continuousMapToLpInfty μ f =ᵐ[μ] f :=
  (ProbabilityTheory.memLp_top_of_continuous μ f.continuous).coeFn_toLp

private lemma continuousMapToLpInfty_one (μ : Measure X) :
    continuousMapToLpInfty μ 1 = 1 := by
  apply Lp.ext
  filter_upwards [continuousMapToLpInfty_ae μ 1, Lp.coeFn_one (E := ℂ) (μ := μ)] with x h1 h2
  simp [h1, h2]

private lemma continuousMapToLpInfty_zero (μ : Measure X) :
    continuousMapToLpInfty μ 0 = 0 := by
  apply Lp.ext
  filter_upwards [continuousMapToLpInfty_ae μ 0, Lp.coeFn_zero ℂ ∞ μ] with x h1 h2
  rw [h1, h2]
  rfl

private lemma continuousMapToLpInfty_add (μ : Measure X) (f g : C(X, ℂ)) :
    continuousMapToLpInfty μ (f + g) = continuousMapToLpInfty μ f + continuousMapToLpInfty μ g := by
  apply Lp.ext
  filter_upwards [continuousMapToLpInfty_ae μ (f + g),
    Lp.coeFn_add (continuousMapToLpInfty μ f) (continuousMapToLpInfty μ g),
    continuousMapToLpInfty_ae μ f, continuousMapToLpInfty_ae μ g] with x hfg hadd hf hg
  rw [hfg, hadd, Pi.add_apply, hf, hg]
  rfl

private lemma continuousMapToLpInfty_mul (μ : Measure X) (f g : C(X, ℂ)) :
    continuousMapToLpInfty μ (f * g) = continuousMapToLpInfty μ f * continuousMapToLpInfty μ g := by
  apply Lp.ext
  filter_upwards [continuousMapToLpInfty_ae μ (f * g),
    Lp.coeFn_mul (continuousMapToLpInfty μ f) (continuousMapToLpInfty μ g),
    continuousMapToLpInfty_ae μ f, continuousMapToLpInfty_ae μ g] with x hfg hmul hf hg
  rw [hfg, hmul, Pi.mul_apply, hf, hg]
  rfl

private lemma continuousMapToLpInfty_star (μ : Measure X) (f : C(X, ℂ)) :
    continuousMapToLpInfty μ (star f) = star (continuousMapToLpInfty μ f) := by
  apply Lp.ext
  filter_upwards [continuousMapToLpInfty_ae μ (star f),
    Lp.coeFn_star (continuousMapToLpInfty μ f),
    continuousMapToLpInfty_ae μ f] with x hsf hs hf
  rw [hsf, hs, Pi.star_apply, hf]
  rfl

private lemma continuousMapToLpInfty_algebraMap (μ : Measure X) (c : ℂ) :
    continuousMapToLpInfty μ (algebraMap ℂ C(X, ℂ) c) = algebraMap ℂ (Lp ℂ ∞ μ) c := by
  apply Lp.ext
  filter_upwards [continuousMapToLpInfty_ae μ (algebraMap ℂ C(X, ℂ) c),
    Lp.coeFn_algebraMap (R := ℂ) (μ := μ) c] with x hc hca
  simp [hc, hca]

/-- The multiplication $\star$-representation of `C(X, ℂ)` on `Lp ℂ 2 μ`. -/
@[expose] noncomputable def multRep (μ : Measure X) : C(X, ℂ) →⋆ₐ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  toFun f := MeasureTheory.Lp.multiplicationOperator (E := ℂ) (continuousMapToLpInfty μ f)
  map_one' := by
    rw [continuousMapToLpInfty_one, ← map_one (algebraMap ℂ (Lp ℂ ∞ μ)),
      MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul]
    rfl
  map_mul' f g := by
    rw [continuousMapToLpInfty_mul,
      ← MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator]
    rfl
  map_zero' := by
    rw [continuousMapToLpInfty_zero, MeasureTheory.Lp.multiplicationOperator_zero]
  map_add' f g := by
    rw [continuousMapToLpInfty_add, MeasureTheory.Lp.multiplicationOperator_add]
  commutes' c := by
    rw [continuousMapToLpInfty_algebraMap, MeasureTheory.Lp.multiplicationOperator_algebraMap]
    rfl
  map_star' f := by
    rw [continuousMapToLpInfty_star, ContinuousLinearMap.star_eq_adjoint,
      MeasureTheory.Lp.adjoint_multiplicationOperator]

/-- Definitional unfolding of `multRep`. -/
theorem multRep_def (μ : Measure X) :
    multRep μ = fun f : C(X, ℂ) ↦
      MeasureTheory.Lp.multiplicationOperator (E := ℂ) (continuousMapToLpInfty μ f) :=
  rfl

/-- Evaluation formula for `multRep`. -/
@[simp, grind =]
theorem multRep_apply (μ : Measure X) (f : C(X, ℂ)) :
    multRep μ f =
      MeasureTheory.Lp.multiplicationOperator (E := ℂ) (continuousMapToLpInfty μ f) :=
  rfl

/-- The constant function `1` in `Lp ℂ 2 μ` serving as cyclic vector for `multRep μ`. -/
noncomputable def multCyclicVec (μ : Measure X) [IsFiniteMeasure μ] : Lp ℂ 2 μ :=
  MeasureTheory.Lp.const 2 μ (1 : ℂ)

/-- Action of `multRep μ f` on `multCyclicVec μ` coincides with `ContinuousMap.toLp 2 μ ℂ f`. -/
theorem multRep_multCyclicVec_eq_toLp (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℂ)) :
    multRep μ f (multCyclicVec μ) = ContinuousMap.toLp 2 μ ℂ f := by
  apply Lp.ext
  filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (continuousMapToLpInfty μ f)
      (multCyclicVec μ),
    continuousMapToLpInfty_ae μ f, Lp.coeFn_const (μ := μ) 2 (1 : ℂ),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f] with x hmul hf h1 htoLp
  change (multRep μ f (multCyclicVec μ) : X → ℂ) x = (ContinuousMap.toLp 2 μ ℂ f : X → ℂ) x
  rw [multRep_apply, hmul, hf, multCyclicVec, h1, Function.const_apply, htoLp]
  simp

/-- Cyclicity of `multCyclicVec μ` for `multRep μ` when `μ` is weakly regular on a compact Hausdorff
space. -/
theorem denseRange_multRep_multCyclicVec [T2Space X] (μ : Measure X)
    [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    DenseRange (fun f : C(X, ℂ) ↦ multRep μ f (multCyclicVec μ)) := by
  have heq : (fun f : C(X, ℂ) ↦ multRep μ f (multCyclicVec μ)) =
      fun f : C(X, ℂ) ↦ ContinuousMap.toLp 2 μ ℂ f :=
    funext (multRep_multCyclicVec_eq_toLp μ)
  rw [heq]
  exact ContinuousMap.toLp_denseRange (E := ℂ) (𝕜 := ℂ) (p := 2) μ ENNReal.ofNat_ne_top

/-- `multRep μ` and `multCyclicVec μ` recover the state `measureState μ`. -/
theorem inner_multCyclicVec_multRep (μ : Measure X) [IsProbabilityMeasure μ] (f : C(X, ℂ)) :
    ⟪multCyclicVec μ, multRep μ f (multCyclicVec μ)⟫_ℂ = (measureState μ).1 f := by
  rw [L2.inner_def, measureState_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const (μ := μ) 2 (1 : ℂ),
    MeasureTheory.Lp.multiplicationOperator_ae (continuousMapToLpInfty μ f) (multCyclicVec μ),
    continuousMapToLpInfty_ae μ f] with x h1 hmul hf
  have hone : (multCyclicVec μ : X → ℂ) x = 1 := by
    rw [show multCyclicVec μ = MeasureTheory.Lp.const 2 μ (1 : ℂ) from rfl, h1,
      Function.const_apply]
  rw [multRep_apply, hmul, hf, hone]
  simp

/-- Canonical unitary equivalence between the GNS Hilbert space of `measureState μ` and
`Lp ℂ 2 μ`, intertwining `gnsRep` with `multRep μ`. -/
noncomputable def multRepGnsEquiv [T2Space X] (μ : Measure X)
    [IsProbabilityMeasure μ] [μ.WeaklyRegular] :
    gnsSpace (measureState μ).1 (measureState μ).2 ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  (TauCeti.stateToPositiveLinearMap (measureState μ).1 (measureState μ).2).gnsEquiv
    (multRep μ).toNonUnitalStarAlgHom (multCyclicVec μ)
    (denseRange_multRep_multCyclicVec μ) (inner_multCyclicVec_multRep μ)

/-- `multRepGnsEquiv μ` maps `gnsVec` to `multCyclicVec μ`. -/
@[simp]
theorem multRepGnsEquiv_gnsVec [T2Space X] (μ : Measure X)
    [IsProbabilityMeasure μ] [μ.WeaklyRegular] :
    multRepGnsEquiv μ (gnsVec (measureState μ).1 (measureState μ).2) = multCyclicVec μ :=
  (TauCeti.stateToPositiveLinearMap (measureState μ).1 (measureState μ).2).gnsEquiv_apply_gnsVector
    (multRep μ) (multCyclicVec μ) (denseRange_multRep_multCyclicVec μ)
    (inner_multCyclicVec_multRep μ)

/-- `multRepGnsEquiv μ` intertwines `gnsRep` with `multRep μ`. -/
@[simp]
theorem multRepGnsEquiv_intertwines [T2Space X] (μ : Measure X)
    [IsProbabilityMeasure μ] [μ.WeaklyRegular]
    (f : C(X, ℂ)) (v : gnsSpace (measureState μ).1 (measureState μ).2) :
    multRepGnsEquiv μ (gnsRep (measureState μ).1 (measureState μ).2 f v) =
      multRep μ f (multRepGnsEquiv μ v) :=
  (TauCeti.stateToPositiveLinearMap
    (measureState μ).1 (measureState μ).2).gnsEquiv_intertwines_unital
    (multRep μ) (multCyclicVec μ) (denseRange_multRep_multCyclicVec μ)
    (inner_multCyclicVec_multRep μ) f v

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma exists_seq_tendsto_of_denseRange {α β : Type*} [PseudoMetricSpace β]
    {f : α → β} (hf : DenseRange f) (y : β) :
    ∃ u : ℕ → α, Tendsto (fun n ↦ f (u n)) atTop (𝓝 y) := by
  have hball : ∀ n : ℕ, ∃ a : α, dist (f a) y < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.mp (hf y) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨a, (dist_comm (f a) y).trans_lt ha⟩
  choose u hu using hball
  refine ⟨u, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hu n).le) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private lemma commute_multiplicationOperator_of_mem_commutant [T2Space X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (g : Lp ℂ ∞ μ) {P : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hP : P ∈ (multRep μ).toNonUnitalStarAlgHom.commutant) :
    Commute (MeasureTheory.Lp.multiplicationOperator (E := ℂ) g) P := by
  let ξ := multCyclicVec μ
  let Mg := MeasureTheory.Lp.multiplicationOperator (E := ℂ) g
  obtain ⟨f_seq, hf_tendsto⟩ :=
    exists_seq_tendsto_of_denseRange (denseRange_multRep_multCyclicVec μ) (Mg ξ)
  have hP_tendsto : Tendsto (fun n ↦ P (multRep μ (f_seq n) ξ)) atTop (𝓝 (P (Mg ξ))) :=
    (P.continuous.tendsto (Mg ξ)).comp hf_tendsto
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hf_tendsto).exists_seq_tendsto_ae
  have hP_sub : Tendsto (fun k ↦ P (multRep μ (f_seq (φ k)) ξ)) atTop (𝓝 (P (Mg ξ))) :=
    hP_tendsto.comp hφ_mono.tendsto_atTop
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hP_sub).exists_seq_tendsto_ae
  have hP_comm_op : ∀ (f : C(X, ℂ)) (w : Lp ℂ 2 μ), P (multRep μ f w) = multRep μ f (P w) :=
    fun f w ↦ DFunLike.congr_fun (NonUnitalStarAlgHom.mem_commutant_iff.mp hP f) w
  have hP_Mg_ξ : P (Mg ξ) = Mg (P ξ) := by
    apply Lp.ext
    have hall_mul : ∀ᵐ x ∂μ, ∀ k : ℕ,
        (P (multRep μ (f_seq (φ (ψ k))) ξ) : X → ℂ) x =
          (multRep μ (f_seq (φ (ψ k))) ξ : X → ℂ) x * (P ξ : X → ℂ) x := by
      rw [ae_all_iff]
      intro k
      have hk : P (multRep μ (f_seq (φ (ψ k))) ξ) =
          MeasureTheory.Lp.multiplicationOperator (E := ℂ)
            (continuousMapToLpInfty μ (f_seq (φ (ψ k)))) (P ξ) :=
        hP_comm_op (f_seq (φ (ψ k))) ξ
      filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae
          (continuousMapToLpInfty μ (f_seq (φ (ψ k)))) (P ξ),
        MeasureTheory.Lp.multiplicationOperator_ae
          (continuousMapToLpInfty μ (f_seq (φ (ψ k)))) ξ,
        Lp.coeFn_const (μ := μ) 2 (1 : ℂ)] with x h1 h2 hone
      have hone' : (ξ : X → ℂ) x = 1 := by
        change (multCyclicVec μ : X → ℂ) x = 1
        rw [show multCyclicVec μ = MeasureTheory.Lp.const 2 μ (1 : ℂ) from rfl, hone,
          Function.const_apply]
      rw [hk, h1]
      change (continuousMapToLpInfty μ (f_seq (φ (ψ k))) : X → ℂ) x • (P ξ : X → ℂ) x =
        (MeasureTheory.Lp.multiplicationOperator (E := ℂ)
          (continuousMapToLpInfty μ (f_seq (φ (ψ k)))) ξ : X → ℂ) x * (P ξ : X → ℂ) x
      rw [h2, hone', smul_eq_mul, smul_eq_mul, mul_one]
    filter_upwards [hφ_ae, hψ_ae, hall_mul,
      MeasureTheory.Lp.multiplicationOperator_ae g ξ,
      MeasureTheory.Lp.multiplicationOperator_ae g (P ξ),
      Lp.coeFn_const (μ := μ) 2 (1 : ℂ)] with x hx1 hx2 hxk hMgξ hMgPξ h1
    have hone' : (ξ : X → ℂ) x = 1 := by
      change (multCyclicVec μ : X → ℂ) x = 1
      rw [show multCyclicVec μ = MeasureTheory.Lp.const 2 μ (1 : ℂ) from rfl, h1,
        Function.const_apply]
    have hx1_sub : Tendsto (fun k ↦ (multRep μ (f_seq (φ (ψ k))) ξ : X → ℂ) x) atTop
        (𝓝 ((Mg ξ : X → ℂ) x)) :=
      hx1.comp hψ_mono.tendsto_atTop
    have hg_eq_Mgξ : g x = (Mg ξ : X → ℂ) x := by
      change g x = (MeasureTheory.Lp.multiplicationOperator (E := ℂ) g ξ : X → ℂ) x
      rw [hMgξ, hone', smul_eq_mul, mul_one]
    have hx_prod : Tendsto (fun k ↦ (P (multRep μ (f_seq (φ (ψ k))) ξ) : X → ℂ) x) atTop
        (𝓝 (g x * (P ξ : X → ℂ) x)) := by
      have heq : (fun k ↦ (P (multRep μ (f_seq (φ (ψ k))) ξ) : X → ℂ) x) =
          fun k ↦ (multRep μ (f_seq (φ (ψ k))) ξ : X → ℂ) x * (P ξ : X → ℂ) x :=
        funext hxk
      rw [heq, hg_eq_Mgξ]
      exact hx1_sub.mul tendsto_const_nhds
    change (P (Mg ξ) : X → ℂ) x = (Mg (P ξ) : X → ℂ) x
    rw [hMgPξ, smul_eq_mul]
    exact tendsto_nhds_unique hx2 hx_prod
  have hcomm_dense : ∀ f : C(X, ℂ), Mg (P (multRep μ f ξ)) = P (Mg (multRep μ f ξ)) := by
    intro f
    have hMf_comm : Commute Mg (multRep μ f) :=
      MeasureTheory.Lp.commute_multiplicationOperator g (continuousMapToLpInfty μ f)
    have h1 : Mg (multRep μ f ξ) = multRep μ f (Mg ξ) := DFunLike.congr_fun hMf_comm ξ
    have h2 : Mg (multRep μ f (P ξ)) = multRep μ f (Mg (P ξ)) :=
      DFunLike.congr_fun hMf_comm (P ξ)
    calc Mg (P (multRep μ f ξ)) = Mg (multRep μ f (P ξ)) := by rw [hP_comm_op f ξ]
      _ = multRep μ f (Mg (P ξ)) := h2
      _ = multRep μ f (P (Mg ξ)) := by rw [← hP_Mg_ξ]
      _ = P (multRep μ f (Mg ξ)) := (hP_comm_op f (Mg ξ)).symm
      _ = P (Mg (multRep μ f ξ)) := by rw [← h1]
  refine (commute_iff_eq _ _).mpr (ContinuousLinearMap.ext fun v ↦ ?_)
  exact congrFun ((denseRange_multRep_multCyclicVec μ).equalizer
    (Mg.comp P).continuous (P.comp Mg).continuous (funext hcomm_dense)) v

/-- **Bicommutant of `multRep μ` is `{M_g : g ∈ L^∞(X, μ)}`**: an operator on `Lp ℂ 2 μ` belongs to
`(multRep μ).toNonUnitalStarAlgHom.vonNeumannAlgebra` if and only if it is multiplication by some
`g : Lp ℂ ∞ μ`. -/
theorem mem_vonNeumannAlgebra_multRep_iff [T2Space X] (μ : Measure X) [IsProbabilityMeasure μ]
    [μ.WeaklyRegular] (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    T ∈ (multRep μ).toNonUnitalStarAlgHom.vonNeumannAlgebra ↔
      ∃ g : Lp ℂ ∞ μ, T = MeasureTheory.Lp.multiplicationOperator (E := ℂ) g := by
  refine ⟨fun hT ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · let ξ := multCyclicVec μ
    let v₀ : Lp ℂ 2 μ := T ξ
    have hT_comm : ∀ f : C(X, ℂ), Commute T (multRep μ f) := by
      intro f
      have hMf_comm : multRep μ f ∈ (multRep μ).toNonUnitalStarAlgHom.commutant := by
        rw [NonUnitalStarAlgHom.mem_commutant_iff]
        intro g
        change (multRep μ).toNonUnitalStarAlgHom f * (multRep μ).toNonUnitalStarAlgHom g =
          (multRep μ).toNonUnitalStarAlgHom g * (multRep μ).toNonUnitalStarAlgHom f
        rw [← map_mul, ← map_mul, mul_comm]
      exact VonNeumannAlgebra.mem_commutant_iff.mp hMf_comm T hT
    have hT_toLp : ∀ f : C(X, ℂ),
        T (ContinuousMap.toLp 2 μ ℂ f) =
          MeasureTheory.Lp.multiplicationOperator (E := ℂ) (continuousMapToLpInfty μ f) v₀ := by
      intro f
      rw [← multRep_multCyclicVec_eq_toLp μ f]
      exact DFunLike.congr_fun (hT_comm f) ξ
    have hv₀_bound : ∀ᵐ x ∂μ, ‖v₀ x‖ ≤ ‖T‖ := by
      by_contra hnot
      have hne_zero : μ {x : X | ‖T‖ < ‖v₀ x‖} ≠ 0 := by
        have hcomp : {x : X | ¬ ‖v₀ x‖ ≤ ‖T‖} = {x : X | ‖T‖ < ‖v₀ x‖} := by
          ext x; exact not_le
        rw [← hcomp]
        exact fun h0 ↦ hnot (ae_iff.mpr h0)
      have hpos_meas : 0 < μ {x : X | ‖T‖ < ‖v₀ x‖} := pos_iff_ne_zero.mpr hne_zero
      have hunion : {x : X | ‖T‖ < ‖v₀ x‖} =
          ⋃ n : ℕ, {x : X | ‖T‖ + 1 / ((n : ℝ) + 1) ≤ ‖v₀ x‖} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        refine ⟨fun hlt ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
          exact ⟨n, by linarith⟩
        · have hinv : 0 < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      rw [hunion] at hpos_meas
      obtain ⟨n, hn_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null
        (fun h0 ↦ (lt_irrefl 0 (h0 ▸ hpos_meas)).elim)
      let c : ℝ := ‖T‖ + 1 / ((n : ℝ) + 1)
      have hinv_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hc_gt : ‖T‖ < c := by dsimp [c]; linarith
      have hc_nonneg : 0 ≤ c := (norm_nonneg T).trans hc_gt.le
      let E : Set X := {x : X | c ≤ ‖v₀ x‖}
      have hE_meas : MeasurableSet E :=
        measurableSet_le measurable_const (Lp.stronglyMeasurable v₀).norm.measurable
      let χ : Lp ℂ 2 μ := indicatorConstLp 2 hE_meas (measure_ne_top μ E) (1 : ℂ)
      have hχ_pos : 0 < ‖χ‖ := by
        rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
        have hμE_pos : 0 < μ.real E := ENNReal.toReal_pos hn_pos.ne' (measure_ne_top μ E)
        exact mul_pos (by simp) (Real.rpow_pos_of_pos hμE_pos _)
      obtain ⟨f_seq, hf_tendsto⟩ :=
        exists_seq_tendsto_of_denseRange (denseRange_multRep_multCyclicVec μ) χ
      obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
        (tendstoInMeasure_of_tendsto_Lp hf_tendsto).exists_seq_tendsto_ae
      have h_liminf_le :
          ∫⁻ x : X, (‖(χ : X → ℂ) x * (v₀ : X → ℂ) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ ≤
            ENNReal.ofReal ((‖T‖ * ‖χ‖) ^ (2 : ℝ)) := by
        have hfatou := lintegral_liminf_le (μ := μ) (u := atTop)
          (f := fun (k : ℕ) (x : X) ↦
            (‖(multRep μ (f_seq (φ k)) ξ : X → ℂ) x * (v₀ : X → ℂ) x‖₊ : ℝ≥0∞) ^ (2 : ℝ))
          fun k : ℕ ↦
            (((Lp.stronglyMeasurable (multRep μ (f_seq (φ k)) ξ)).mul
              (Lp.stronglyMeasurable v₀)).eNorm.pow_const (2 : ℝ))
        have hae_lim : ∀ᵐ x ∂μ,
            (‖(χ : X → ℂ) x * (v₀ : X → ℂ) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
              liminf (fun k : ℕ ↦
                (‖(multRep μ (f_seq (φ k)) ξ : X → ℂ) x * (v₀ : X → ℂ) x‖₊ : ℝ≥0∞) ^ (2 : ℝ))
                atTop := by
          filter_upwards [hφ_ae] with x hx
          have hlim : Tendsto (fun k : ℕ ↦
              (‖(multRep μ (f_seq (φ k)) ξ : X → ℂ) x * (v₀ : X → ℂ) x‖₊ : ℝ≥0∞) ^ (2 : ℝ))
              atTop (𝓝 ((‖(χ : X → ℂ) x * (v₀ : X → ℂ) x‖₊ : ℝ≥0∞) ^ (2 : ℝ))) :=
            ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp
              ((ENNReal.continuous_coe.tendsto _).comp
                ((continuous_nnNorm.tendsto _).comp (hx.mul tendsto_const_nhds)))
          exact hlim.liminf_eq.ge
        refine (lintegral_mono_ae hae_lim).trans (hfatou.trans ?_)
        have hterm_le : ∀ k : ℕ,
            ∫⁻ x : X,
              (‖(multRep μ (f_seq (φ k)) ξ : X → ℂ) x * (v₀ : X → ℂ) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ ≤
              ENNReal.ofReal ((‖T‖ * ‖multRep μ (f_seq (φ k)) ξ‖) ^ (2 : ℝ)) := by
          intro k
          have hnorm_k :
              ∫⁻ x : X,
                (‖(multRep μ (f_seq (φ k)) ξ : X → ℂ) x * (v₀ : X → ℂ) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ =
                ENNReal.ofReal (‖multRep μ (f_seq (φ k)) v₀‖ ^ (2 : ℝ)) := by
            have hae_eq : ∀ᵐ x ∂μ,
                (‖(multRep μ (f_seq (φ k)) ξ : X → ℂ) x * (v₀ : X → ℂ) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
                  (‖(multRep μ (f_seq (φ k)) v₀ : X → ℂ) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
              filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae
                  (continuousMapToLpInfty μ (f_seq (φ k))) ξ,
                MeasureTheory.Lp.multiplicationOperator_ae
                  (continuousMapToLpInfty μ (f_seq (φ k))) v₀,
                Lp.coeFn_const (μ := μ) 2 (1 : ℂ)] with x h1 h2 hone
              have hone' : (ξ : X → ℂ) x = 1 := by
                change (multCyclicVec μ : X → ℂ) x = 1
                rw [show multCyclicVec μ = MeasureTheory.Lp.const 2 μ (1 : ℂ) from rfl, hone,
                  Function.const_apply]
              simp only [multRep_apply]
              rw [h1, h2, hone', smul_eq_mul, smul_eq_mul, mul_one]
            rw [lintegral_congr_ae hae_eq, Lp.norm_def, Real.rpow_two,
              ENNReal.ofReal_pow (ENNReal.toReal_nonneg) 2,
              ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
            simp only [eLpNorm, Lp.aestronglyMeasurable, OfNat.ofNat_ne_zero, ↓reduceIte,
              ENNReal.ofNat_ne_top, eLpNorm', ENNReal.toReal_ofNat, one_div]
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
              inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
            rfl
          rw [hnorm_k]
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num))
          dsimp only [ξ]
          rw [multRep_multCyclicVec_eq_toLp, multRep_apply, ← hT_toLp]
          exact T.le_opNorm _
        have hlim_rhs : Tendsto
            (fun k ↦ ENNReal.ofReal ((‖T‖ * ‖multRep μ (f_seq (φ k)) ξ‖) ^ (2 : ℝ)))
            atTop (𝓝 (ENNReal.ofReal ((‖T‖ * ‖χ‖) ^ (2 : ℝ)))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp
            (((Real.continuous_rpow_const (q := (2 : ℝ)) (by norm_num)).tendsto _).comp
              (tendsto_const_nhds.mul
                ((continuous_norm.tendsto χ).comp (hf_tendsto.comp hφ_mono.tendsto_atTop))))
        exact (liminf_le_liminf (Eventually.of_forall hterm_le)).trans
          (le_of_eq hlim_rhs.liminf_eq)
      have h_lhs_ge :
          ENNReal.ofReal ((c * ‖χ‖) ^ (2 : ℝ)) ≤
            ∫⁻ x : X, (‖(χ : X → ℂ) x * (v₀ : X → ℂ) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ := by
        have hχ_norm :
            ENNReal.ofReal ((c * ‖χ‖) ^ (2 : ℝ)) =
              ∫⁻ x : X, (ENNReal.ofReal c * (‖(χ : X → ℂ) x‖₊ : ℝ≥0∞)) ^ (2 : ℝ) ∂μ := by
          have h1 : ENNReal.ofReal (‖χ‖ ^ (2 : ℝ)) =
              ∫⁻ x : X, (‖(χ : X → ℂ) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ := by
            rw [Lp.norm_def, Real.rpow_two, ENNReal.ofReal_pow (ENNReal.toReal_nonneg) 2,
              ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top χ)]
            simp only [eLpNorm, Lp.aestronglyMeasurable, OfNat.ofNat_ne_zero, ↓reduceIte,
              ENNReal.ofNat_ne_top, eLpNorm', ENNReal.toReal_ofNat, one_div]
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
              inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
            rfl
          rw [Real.mul_rpow hc_nonneg (norm_nonneg χ), ENNReal.ofReal_mul (by positivity), h1,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ← ENNReal.ofReal_rpow_of_nonneg hc_nonneg (by norm_num)]
        rw [hχ_norm]
        refine lintegral_mono_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (s := E) (hs := hE_meas)
          (hμs := measure_ne_top μ E) (c := (1 : ℂ))] with x hx
        rw [hx]
        by_cases hxE : x ∈ E
        · simp only [Set.indicator_of_mem hxE, nnNorm_one, ENNReal.coe_one, mul_one, one_mul]
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          exact ENNReal.ofReal_le_iff_le_toReal (by simp) |>.mpr hxE
        · simp [Set.indicator_of_notMem hxE]
      have hle_fin := h_lhs_ge.trans h_liminf_le
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_fin
      have hsq : c * ‖χ‖ ≤ ‖T‖ * ‖χ‖ := by
        have h1 : ((c * ‖χ‖) ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) ≤
            ((‖T‖ * ‖χ‖) ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hreal (by norm_num)
        rwa [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          mul_inv_cancel₀ (by norm_num), Real.rpow_one, Real.rpow_one] at h1
      exact (not_le_of_gt hc_gt) (le_of_mul_le_mul_right hsq hχ_pos)
    have hv₀_top : MemLp v₀ ∞ μ := memLp_top_of_bound (Lp.aestronglyMeasurable v₀) ‖T‖ hv₀_bound
    let g : Lp ℂ ∞ μ := hv₀_top.toLp v₀
    refine ⟨g, ContinuousLinearMap.ext fun w ↦ ?_⟩
    have hagree : ∀ f : C(X, ℂ),
        T (ContinuousMap.toLp 2 μ ℂ f) =
          MeasureTheory.Lp.multiplicationOperator (E := ℂ) g (ContinuousMap.toLp 2 μ ℂ f) := by
      intro f
      rw [hT_toLp f]
      apply Lp.ext
      filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (continuousMapToLpInfty μ f) v₀,
        MeasureTheory.Lp.multiplicationOperator_ae g (ContinuousMap.toLp 2 μ ℂ f),
        continuousMapToLpInfty_ae μ f,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f,
        hv₀_top.coeFn_toLp] with x h1 h2 hf htoLp hg
      rw [h1, h2, hf, htoLp, hg]
      simp [mul_comm]
    exact congrFun ((ContinuousMap.toLp_denseRange (E := ℂ) (𝕜 := ℂ) (p := 2) μ
      ENNReal.ofNat_ne_top).equalizer
      T.continuous (MeasureTheory.Lp.multiplicationOperator (E := ℂ) g).continuous
      (funext hagree)) w
  · rw [hg]
    refine VonNeumannAlgebra.mem_iff_forall_commutant_isStarProjection.mpr fun P hP _ ↦ ?_
    exact commute_multiplicationOperator_of_mem_commutant μ g hP

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] in
/-- The pointwise a.e. order on `Lp ℂ ∞ μ` makes `Lp ℂ ∞ μ` a `StarOrderedRing`. -/
theorem starOrderedRingLpInfty (μ : Measure X) : StarOrderedRing (Lp ℂ ∞ μ) := by
  refine StarOrderedRing.of_le_iff fun x y ↦ ⟨fun hxy ↦ ?_, fun ⟨s, hys⟩ ↦ ?_⟩
  · have hsub : (0 : Lp ℂ ∞ μ) ≤ y - x := sub_nonneg.mpr hxy
    have hae : ∀ᵐ t ∂μ, (0 : ℂ) ≤ (y - x) t := (Lp.coeFn_nonneg (y - x)).mpr hsub
    let s_fun : X → ℂ := fun t ↦ ((√((y - x) t).re : ℝ) : ℂ)
    have hs_meas : AEStronglyMeasurable s_fun μ :=
      ((Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp Complex.continuous_re)).measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (y - x)).aemeasurable).aestronglyMeasurable
    have hs_bound : ∀ᵐ t ∂μ, ‖s_fun t‖ ≤ √‖y - x‖ := by
      filter_upwards [hae, Lp.ae_norm_le_norm_top (y - x)] with t ht hnorm
      have hre_nonneg : 0 ≤ ((y - x) t).re := (Complex.nonneg_iff.mp ht).1
      have hre_le : ((y - x) t).re ≤ ‖y - x‖ :=
        (Complex.re_le_norm ((y - x) t)).trans hnorm
      change ‖((√((y - x) t).re : ℝ) : ℂ)‖ ≤ √‖y - x‖
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt hre_le
    have hs_mem : MemLp s_fun ∞ μ := memLp_top_of_bound hs_meas (√‖y - x‖) hs_bound
    let s : Lp ℂ ∞ μ := hs_mem.toLp s_fun
    refine ⟨s, Lp.ext ?_⟩
    filter_upwards [hae, Lp.coeFn_add x (star s * s),
      MeasureTheory.Lp.coeFn_mul (star s) s, Lp.coeFn_star s, hs_mem.coeFn_toLp,
      Lp.coeFn_sub y x] with t ht hadd hmul hstar hs hsub_t
    have hre_nonneg : 0 ≤ ((y - x) t).re := (Complex.nonneg_iff.mp ht).1
    have him0 : ((y - x) t).im = 0 := ((Complex.nonneg_iff.mp ht).2).symm
    rw [hadd, Pi.add_apply, hmul, Pi.mul_apply, hstar, Pi.star_apply, hs]
    change y t = x t + star ((√((y - x) t).re : ℝ) : ℂ) * ((√((y - x) t).re : ℝ) : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hre_nonneg]
    have hre_eq : (((y - x) t).re : ℂ) = (y - x) t := by
      apply Complex.ext
      · simp
      · simp only [Complex.ofReal_im, him0]
    rw [hre_eq, hsub_t, Pi.sub_apply, add_sub_cancel]
  · rw [hys, le_add_iff_nonneg_right, ← Lp.coeFn_nonneg]
    filter_upwards [MeasureTheory.Lp.coeFn_mul (star s) s, Lp.coeFn_star s] with t hmul hstar
    rw [hmul, Pi.mul_apply, hstar, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow]
    exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, (Complex.ofReal_im _).symm⟩

private noncomputable def multLinftyStarAlgHom (μ : Measure X) :
    Lp ℂ ∞ μ →⋆ₐ[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) where
  toFun g := MeasureTheory.Lp.multiplicationOperator (E := ℂ) g
  map_one' := by
    rw [← map_one (algebraMap ℂ (Lp ℂ ∞ μ)),
      MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul]
    rfl
  map_mul' a b :=
    (MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator a b).symm
  map_zero' := MeasureTheory.Lp.multiplicationOperator_zero
  map_add' a b := MeasureTheory.Lp.multiplicationOperator_add a b
  commutes' c := by
    rw [MeasureTheory.Lp.multiplicationOperator_algebraMap]
    rfl
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, MeasureTheory.Lp.adjoint_multiplicationOperator]

omit [BorelSpace X] in
private lemma multLinftyStarAlgHom_injective (μ : Measure X) [IsProbabilityMeasure μ] :
    Function.Injective (multLinftyStarAlgHom μ) := by
  intro a b hab
  apply sub_eq_zero.mp
  rw [← norm_eq_zero, ← MeasureTheory.Lp.norm_multiplicationOperator (E := ℂ) (a - b)]
  change ‖multLinftyStarAlgHom μ (a - b)‖ = 0
  rw [map_sub, hab, sub_self, norm_zero]

private lemma strongDilationLe_measureState_iff_exists_ucp_linfty_aux [T2Space X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : OperatorSubsystem C(X, ℂ)) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.WeaklyRegular]
    (π : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (U : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hU_vec : U ξ = multCyclicVec μ)
    (hU_int : ∀ (f : C(X, ℂ)) (v : H), U (π f v) = multRep μ f (U v)) :
    let _ : StarOrderedRing (Lp ℂ ∞ μ) := starOrderedRingLpInfty μ
    (∃ Ψ : C(X, ℂ) →CP (H →L[ℂ] H),
      Ψ 1 = 1 ∧
      (∀ f : C(X, ℂ), Ψ f ∈ π.toNonUnitalStarAlgHom.vonNeumannAlgebra) ∧
      (∀ s ∈ S, Ψ s = π s) ∧
      ∀ f : C(X, ℂ), ⟪ξ, Ψ f ξ⟫_ℂ = (measureState ν).1 f) ↔
      ∃ Φ : C(X, ℂ) →CP Lp ℂ ∞ μ,
        Φ 1 = 1 ∧
        (∀ s ∈ S, Φ s = continuousMapToLpInfty μ s) ∧
        ∀ f : C(X, ℂ), ∫ x, (Φ f : X → ℂ) x ∂μ = ∫ x, f x ∂ν := by
  let _ : StarOrderedRing (Lp ℂ ∞ μ) := starOrderedRingLpInfty μ
  let UCLM : H →L[ℂ] Lp ℂ 2 μ := U.toContinuousLinearEquiv.toContinuousLinearMap
  let UinvCLM : Lp ℂ 2 μ →L[ℂ] H := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hUCLM_adj : UCLM.adjoint = UinvCLM := by
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    exact fun x y ↦ U.symm.inner_map_eq_flip x y
  have hUinvCLM_adj : UinvCLM.adjoint = UCLM := by
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    exact fun x y ↦ U.inner_map_eq_flip x y
  refine ⟨fun ⟨Ψ, hΨ1, hΨ_mem, hΨS, hΨvec⟩ ↦ ?_, fun ⟨Φ, hΦ1, hΦS, hΦint⟩ ↦ ?_⟩
  · let Ψ' : C(X, ℂ) →CP (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
      CStarAlgebra.compressionCP Ψ.stinespringRep.toNonUnitalStarAlgHom
        (Ψ.stinespringOp.comp UinvCLM)
    have hΨ'_apply : ∀ f : C(X, ℂ), Ψ' f = UCLM.comp ((Ψ f).comp UinvCLM) := fun f ↦ by
      rw [CStarAlgebra.compressionCP_apply, ContinuousLinearMap.adjoint_comp, hUinvCLM_adj]
      change UCLM.comp ((Ψ.stinespringOp.adjoint.comp
        ((Ψ.stinespringRep f).comp Ψ.stinespringOp)).comp UinvCLM) = _
      rw [Ψ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp f]
    have hΨ'_mem : ∀ f : C(X, ℂ),
        Ψ' f ∈ (multRep μ).toNonUnitalStarAlgHom.vonNeumannAlgebra := by
      intro f
      rw [← (multRep μ).toNonUnitalStarAlgHom.commutant_commutant,
        VonNeumannAlgebra.mem_commutant_iff]
      intro T₂ hT₂
      let T₁ : H →L[ℂ] H := UinvCLM.comp (T₂.comp UCLM)
      have hT₁_comm : T₁ ∈ π.toNonUnitalStarAlgHom.vonNeumannAlgebra.commutant := by
        change T₁ ∈ π.toNonUnitalStarAlgHom.commutant
        rw [NonUnitalStarAlgHom.mem_commutant_iff]
        intro c
        have hc₂ : T₂ * multRep μ c = multRep μ c * T₂ :=
          NonUnitalStarAlgHom.mem_commutant_iff.mp hT₂ c
        refine ContinuousLinearMap.ext fun x ↦ ?_
        have hx := DFunLike.congr_fun hc₂ (U x)
        change T₂ (multRep μ c (U x)) = multRep μ c (T₂ (U x)) at hx
        rw [← hU_int c x] at hx
        have hx' := congrArg U.symm hx
        change U.symm (T₂ (U (π c x))) = U.symm (multRep μ c (T₂ (U x))) at hx'
        have hsymm : U.symm (multRep μ c (T₂ (U x))) = π c (U.symm (T₂ (U x))) := by
          apply U.injective
          rw [U.apply_symm_apply, hU_int c (U.symm (T₂ (U x))), U.apply_symm_apply]
        rw [hsymm] at hx'
        exact hx'
      have hΨT₁ : Ψ f * T₁ = T₁ * Ψ f :=
        VonNeumannAlgebra.mem_commutant_iff.mp hT₁_comm (Ψ f) (hΨ_mem f)
      refine ContinuousLinearMap.ext fun y ↦ ?_
      have hy := DFunLike.congr_fun hΨT₁ (U.symm y)
      change Ψ f (U.symm (T₂ (U (U.symm y)))) = U.symm (T₂ (U (Ψ f (U.symm y)))) at hy
      rw [U.apply_symm_apply] at hy
      have hy' := congrArg U hy
      rw [U.apply_symm_apply] at hy'
      rw [hΨ'_apply f]
      exact hy'.symm
    choose g hg using fun f : C(X, ℂ) ↦
      (mem_vonNeumannAlgebra_multRep_iff μ (Ψ' f)).mp (hΨ'_mem f)
    have hg_inj : ∀ {a b : Lp ℂ ∞ μ},
        multLinftyStarAlgHom μ a = multLinftyStarAlgHom μ b → a = b :=
      fun h ↦ multLinftyStarAlgHom_injective μ h
    let gLin : C(X, ℂ) →ₗ[ℂ] Lp ℂ ∞ μ :=
      { toFun := g
        map_add' := fun f₁ f₂ ↦ hg_inj (by
          change MeasureTheory.Lp.multiplicationOperator (E := ℂ) (g (f₁ + f₂)) =
            MeasureTheory.Lp.multiplicationOperator (E := ℂ) (g f₁ + g f₂)
          rw [← hg (f₁ + f₂), map_add, MeasureTheory.Lp.multiplicationOperator_add,
            ← hg f₁, ← hg f₂])
        map_smul' := fun c f ↦ hg_inj (by
          change MeasureTheory.Lp.multiplicationOperator (E := ℂ) (g (c • f)) =
            MeasureTheory.Lp.multiplicationOperator (E := ℂ) (c • g f)
          rw [← hg (c • f), map_smul, MeasureTheory.Lp.multiplicationOperator_smul, ← hg f]) }
    let Φ : C(X, ℂ) →CP Lp ℂ ∞ μ :=
      { toLinearMap := gLin
        map_cstarMatrix_nonneg' := fun k M hM ↦ by
          let ιM := (multLinftyStarAlgHom μ).toNonUnitalStarAlgHom
          have hinj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin k) ιM) :=
            fun A₁ A₂ h ↦ CStarMatrix.ext fun r s ↦
              hg_inj (congr_fun (congr_fun h r) s)
          refine (NonUnitalStarAlgHom.map_le_map_iff (CStarMatrix.mapₙₐ ιM) hinj).mp ?_
          rw [map_zero]
          have hmap : CStarMatrix.mapₙₐ ιM (M.map gLin) = M.map Ψ' :=
            CStarMatrix.ext fun r s ↦ (hg (M r s)).symm
          rw [hmap]
          exact Ψ'.map_cstarMatrix_nonneg' k M hM }
    refine ⟨Φ, ?_, ?_, ?_⟩
    · apply hg_inj
      change MeasureTheory.Lp.multiplicationOperator (E := ℂ) (g 1) = multLinftyStarAlgHom μ 1
      rw [← hg 1, hΨ'_apply 1, hΨ1, map_one]
      refine ContinuousLinearMap.ext fun y ↦ ?_
      change U ((1 : H →L[ℂ] H) (U.symm y)) = (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) y
      rw [one_apply_eq_self, one_apply_eq_self, U.apply_symm_apply]
    · intro s hs
      apply hg_inj
      change MeasureTheory.Lp.multiplicationOperator (E := ℂ) (g s) =
        MeasureTheory.Lp.multiplicationOperator (E := ℂ) (continuousMapToLpInfty μ s)
      rw [← hg s, hΨ'_apply s, hΨS s hs]
      refine ContinuousLinearMap.ext fun y ↦ ?_
      change U (π s (U.symm y)) = multRep μ s y
      rw [hU_int s (U.symm y), U.apply_symm_apply]
    · intro f
      have h1 : ∫ x, (g f : X → ℂ) x ∂μ = ⟪multCyclicVec μ, Ψ' f (multCyclicVec μ)⟫_ℂ := by
        rw [hg f, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_const (μ := μ) 2 (1 : ℂ),
          MeasureTheory.Lp.multiplicationOperator_ae (g f) (multCyclicVec μ)] with x h1 hmul
        rw [hmul, multCyclicVec, h1, Function.const_apply]
        simp
      rw [← measureState_apply ν f, ← hΨvec f]
      change ∫ x, (g f : X → ℂ) x ∂μ = _
      rw [h1, hΨ'_apply f]
      have hU_symm : U.symm (multCyclicVec μ) = ξ := by
        rw [← hU_vec, U.symm_apply_apply]
      change ⟪multCyclicVec μ, U (Ψ f (U.symm (multCyclicVec μ)))⟫_ℂ = _
      rw [hU_symm, ← hU_vec, U.inner_map_map]
  · let Ψ' : C(X, ℂ) →CP (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
      { toLinearMap := (multLinftyStarAlgHom μ).toLinearMap.comp Φ.toLinearMap
        map_cstarMatrix_nonneg' := fun k M hM ↦ by
          have hmap : M.map ((multLinftyStarAlgHom μ).toLinearMap.comp Φ.toLinearMap) =
              CStarMatrix.mapₙₐ (multLinftyStarAlgHom μ).toNonUnitalStarAlgHom (M.map Φ) :=
            CStarMatrix.ext fun _ _ ↦ rfl
          rw [hmap]
          exact map_nonneg (CStarMatrix.mapₙₐ (multLinftyStarAlgHom μ).toNonUnitalStarAlgHom)
            (Φ.map_cstarMatrix_nonneg' k M hM) }
    let Ψ : C(X, ℂ) →CP (H →L[ℂ] H) :=
      CStarAlgebra.compressionCP Ψ'.stinespringRep.toNonUnitalStarAlgHom
        (Ψ'.stinespringOp.comp UCLM)
    have hΨ_apply : ∀ f : C(X, ℂ), Ψ f = UinvCLM.comp ((Ψ' f).comp UCLM) := fun f ↦ by
      rw [CStarAlgebra.compressionCP_apply, ContinuousLinearMap.adjoint_comp, hUCLM_adj]
      change UinvCLM.comp ((Ψ'.stinespringOp.adjoint.comp
        ((Ψ'.stinespringRep f).comp Ψ'.stinespringOp)).comp UCLM) = _
      rw [Ψ'.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp f]
    refine ⟨Ψ, ?_, ?_, ?_, ?_⟩
    · rw [hΨ_apply 1]
      have hΨ'1 : Ψ' 1 = 1 := by
        change multLinftyStarAlgHom μ (Φ 1) = 1
        rw [hΦ1, map_one]
      rw [hΨ'1]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      change U.symm (U x) = x
      exact U.symm_apply_apply x
    · intro f
      rw [← π.toNonUnitalStarAlgHom.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
      intro T₁ hT₁
      let T₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := UCLM.comp (T₁.comp UinvCLM)
      have hT₂_comm : T₂ ∈ (multRep μ).toNonUnitalStarAlgHom.vonNeumannAlgebra.commutant := by
        change T₂ ∈ (multRep μ).toNonUnitalStarAlgHom.commutant
        rw [NonUnitalStarAlgHom.mem_commutant_iff]
        intro c
        have hc₁ : T₁ * π c = π c * T₁ := NonUnitalStarAlgHom.mem_commutant_iff.mp hT₁ c
        refine ContinuousLinearMap.ext fun y ↦ ?_
        have hy := DFunLike.congr_fun hc₁ (U.symm y)
        change T₁ (π c (U.symm y)) = π c (T₁ (U.symm y)) at hy
        have hy' := congrArg U hy
        rw [hU_int c (T₁ (U.symm y))] at hy'
        change U (T₁ (U.symm (multRep μ c y))) = multRep μ c (U (T₁ (U.symm y)))
        have hsymm : U.symm (multRep μ c y) = π c (U.symm y) := by
          apply U.injective
          rw [U.apply_symm_apply, hU_int c (U.symm y), U.apply_symm_apply]
        rw [hsymm]
        exact hy'
      have hΨ'T₂ : Ψ' f * T₂ = T₂ * Ψ' f := by
        have hmem : Ψ' f ∈ (multRep μ).toNonUnitalStarAlgHom.vonNeumannAlgebra :=
          (mem_vonNeumannAlgebra_multRep_iff μ (Ψ' f)).mpr ⟨Φ f, rfl⟩
        exact VonNeumannAlgebra.mem_commutant_iff.mp hT₂_comm (Ψ' f) hmem
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hx := DFunLike.congr_fun hΨ'T₂ (U x)
      change Ψ' f (U (T₁ (U.symm (U x)))) = U (T₁ (U.symm (Ψ' f (U x)))) at hx
      rw [U.symm_apply_apply] at hx
      have hx' := congrArg U.symm hx
      rw [U.symm_apply_apply] at hx'
      rw [hΨ_apply f]
      exact hx'.symm
    · intro s hs
      rw [hΨ_apply s]
      have hΨ's : Ψ' s = multRep μ s := by
        change multLinftyStarAlgHom μ (Φ s) = multRep μ s
        rw [hΦS s hs]
        rfl
      rw [hΨ's]
      refine ContinuousLinearMap.ext fun x ↦ ?_
      change U.symm (multRep μ s (U x)) = π s x
      rw [← hU_int s x, U.symm_apply_apply]
    · intro f
      rw [hΨ_apply f, measureState_apply, ← hΦint f]
      change ⟪ξ, U.symm (Ψ' f (U ξ))⟫_ℂ = _
      rw [hU_vec, ← U.inner_map_map, U.apply_symm_apply, hU_vec]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const (μ := μ) 2 (1 : ℂ),
        MeasureTheory.Lp.multiplicationOperator_ae (Φ f) (multCyclicVec μ)] with x h1 hmul
      have hone : (multCyclicVec μ : X → ℂ) x = 1 := by
        rw [show multCyclicVec μ = MeasureTheory.Lp.const 2 μ (1 : ℂ) from rfl, h1,
          Function.const_apply]
      have hΨ'f : Ψ' f = MeasureTheory.Lp.multiplicationOperator (E := ℂ) (Φ f) := rfl
      rw [hΨ'f, hmul, hone]
      simp

/-- **Characterization of strong dilation for probability measures via $L^\infty$-valued UCP
maps**: `StrongDilationLe S (measureState μ) (measureState ν)` holds if and only if there is a
unital completely positive map `Φ : C(X, ℂ) →CP Lp ℂ ∞ μ` fixing `S` and pulling `μ` back to
`ν`. -/
theorem strongDilationLe_measureState_iff_exists_ucp_linfty [T2Space X]
    (S : OperatorSubsystem C(X, ℂ)) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.WeaklyRegular] :
    let _ : StarOrderedRing (Lp ℂ ∞ μ) := starOrderedRingLpInfty μ
    StrongDilationLe S (measureState μ) (measureState ν) ↔
      ∃ Φ : C(X, ℂ) →CP Lp ℂ ∞ μ,
        Φ 1 = 1 ∧
        (∀ s ∈ S, Φ s = continuousMapToLpInfty μ s) ∧
        ∀ f : C(X, ℂ), ∫ x, (Φ f : X → ℂ) x ∂μ = ∫ x, f x ∂ν :=
  strongDilationLe_measureState_iff_exists_ucp_linfty_aux S μ ν
    (gnsRep (measureState μ).1 (measureState μ).2)
    (gnsVec (measureState μ).1 (measureState μ).2)
    (multRepGnsEquiv μ) (multRepGnsEquiv_gnsVec μ) (multRepGnsEquiv_intertwines μ)

end MultiplicationGNS

end Papers.arxiv_2608_17868
