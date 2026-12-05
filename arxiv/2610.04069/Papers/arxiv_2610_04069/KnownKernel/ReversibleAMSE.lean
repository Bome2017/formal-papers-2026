module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2610_04069.KnownKernel.CLTAndSummability

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Known-Kernel Look-Ahead Estimators: Reversible AMSE Reduction (Theorem 2.1, Part 2)

Formalizes Theorem 2.1, part 2 (`thm:monotone-amse` in `sec-theory-known-kernel.tex`, proof in
`appendix1.tex`, lines 403–656) and the Hilbert-basis trace representation
(`eq:totalvariance:from:clt`) in `arXiv:2610.04069v1`:

* **Complex `L²(π)` Markov and fundamental operators**: `memLp_markovOp`, `markovOp`,
  `markovOp_def`, `markovOp_ae_eq`, `norm_markovOp_le`, `isSelfAdjoint_markovOp`,
  `stationaryOneLp`, `stationaryProj`, `centeredMarkovOp`, `centeredMarkovOp_pow_succ`,
  `norm_centeredMarkovOp_pow_succ_le_of_tvDist`, `fundamentalOp`, `isSelfAdjoint_fundamentalOp`,
  and `commute_fundamentalOp_markovOp`.
* **Positivity in the Loewner C⋆-order**: `two_nsmul_fundamentalOp_sub_one_nonneg`,
  `one_sub_markovOp_sq_nonneg`, and
  `two_nsmul_fundamentalOp_sub_one_mul_one_sub_markovOp_sq_nonneg` via `Commute.mul_nonneg`.
* **Hilbert-basis trace representation and Theorem 2.1, part 2**: `basisVecLp`,
  `normalizedBasisLp`, `asymptoticVarPt_eq_re_inner`, `asymptoticVarPt_eq_re_inner_normalized`,
  `eq_totalvariance_from_clt`, `asymptoticVarPt_succ_le`, `thm_2_1_reversible_amse`, and
  `asymptoticMSE_succ_le_of_isReversible`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. L²(π) Markov Operator, Stationary Projector, and Centered Operator -/

section StationaryProj

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private abbrev lpRe {π : Measure 𝒳} (u : Lp ℂ 2 π) (x : 𝒳) : ℝ := (u x).re
private abbrev lpIm {π : Measure 𝒳} (u : Lp ℂ 2 π) (x : 𝒳) : ℝ := (u x).im
private lemma memLp_lpRe {π : Measure 𝒳} (u : Lp ℂ 2 π) : MemLp (lpRe u) 2 π :=
  Complex.reCLM.comp_memLp u
private lemma memLp_lpIm {π : Measure 𝒳} (u : Lp ℂ 2 π) : MemLp (lpIm u) 2 π :=
  Complex.imCLM.comp_memLp u

private lemma norm_sq_lp_eq {π : Measure 𝒳} (u : Lp ℂ 2 π) :
    ‖u‖ ^ 2 = ∫ x, lpRe u x ^ 2 ∂π + ∫ x, lpIm u x ^ 2 ∂π := by
  have h1 : ‖u‖ ^ 2 = RCLike.re ⟪u, u⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
  have h2 : RCLike.re ⟪u, u⟫_ℂ = ∫ x, ‖u x‖ ^ 2 ∂π := by
    rw [L2.inner_def, ← integral_re (L2.integrable_inner u u)]
    exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u x))
  have h3 : (fun x ↦ ‖u x‖ ^ 2) = fun x ↦ lpRe u x ^ 2 + lpIm u x ^ 2 := by
    ext x; rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  rw [h1, h2, h3, integral_add (memLp_lpRe u).integrable_sq (memLp_lpIm u).integrable_sq]

/-- Constant `1` function in `Lp ℂ 2 π`. -/
def stationaryOneLp (π : Measure 𝒳) [IsProbabilityMeasure π] : Lp ℂ 2 π :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top π univ) (1 : ℂ)

/-- Definitional unfolding of `stationaryOneLp`. -/
theorem stationaryOneLp_def (π : Measure 𝒳) [IsProbabilityMeasure π] :
    stationaryOneLp π = indicatorConstLp 2 MeasurableSet.univ (measure_ne_top π univ) (1 : ℂ) :=
  by rfl

/-- Unit-norm property `‖stationaryOneLp π‖ = 1`. -/
@[simp]
theorem norm_stationaryOneLp (π : Measure 𝒳) [IsProbabilityMeasure π] :
    ‖stationaryOneLp π‖ = 1 := by
  rw [stationaryOneLp_def, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp [probReal_univ]

/-- Stationary rank-one projection `Π h = (∫ h dπ) • 1` on `Lp ℂ 2 π`. -/
def stationaryProj (π : Measure 𝒳) [IsProbabilityMeasure π] : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π :=
  InnerProductSpace.rankOne ℂ (stationaryOneLp π) (stationaryOneLp π)

/-- Definitional unfolding of `stationaryProj`. -/
theorem stationaryProj_def (π : Measure 𝒳) [IsProbabilityMeasure π] :
    stationaryProj π = InnerProductSpace.rankOne ℂ (stationaryOneLp π) (stationaryOneLp π) :=
  by rfl

/-- Evaluation formula `stationaryProj π u = (∫ x, u x ∂π) • stationaryOneLp π`. -/
theorem stationaryProj_apply (π : Measure 𝒳) [IsProbabilityMeasure π] (u : Lp ℂ 2 π) :
    stationaryProj π u = (∫ x, u x ∂π) • stationaryOneLp π := by
  rw [stationaryProj_def, InnerProductSpace.rankOne_apply, stationaryOneLp_def,
    L2.inner_indicatorConstLp_one, setIntegral_univ]

/-- Self-adjointness of `stationaryProj π`. -/
theorem isSelfAdjoint_stationaryProj (π : Measure 𝒳) [IsProbabilityMeasure π] :
    IsSelfAdjoint (stationaryProj π) :=
  (InnerProductSpace.isStarProjection_rankOne_self (norm_stationaryOneLp π)).isSelfAdjoint

/-- Idempotence `stationaryProj π ^ 2 = stationaryProj π`. -/
theorem stationaryProj_sq (π : Measure 𝒳) [IsProbabilityMeasure π] :
    stationaryProj π ^ 2 = stationaryProj π := by
  rw [sq]; exact (InnerProductSpace.isIdempotentElem_rankOne_self (norm_stationaryOneLp π)).eq

/-- Positivity `0 ≤ stationaryProj π` in the Loewner order. -/
theorem stationaryProj_nonneg (π : Measure 𝒳) [IsProbabilityMeasure π] : 0 ≤ stationaryProj π :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self _)

private lemma integral_integralOp_mul_eq_of_isReversible {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) (hrev : P.IsReversible π)
    {f g : 𝒳 → ℝ} (hf : MemLp f 2 π) (hg : MemLp g 2 π) :
    ∫ x, P.integralOp f x * g x ∂π = ∫ x, f x * P.integralOp g x ∂π := by
  let μ : Measure (𝒳 × 𝒳) := π ⊗ₘ P
  have hswap : μ.map Prod.swap = μ := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.map_apply measurable_swap (hs.prod ht), Set.preimage_swap_prod,
      Measure.compProd_apply_prod ht hs, Measure.compProd_apply_prod hs ht]
    exact hrev ht hs
  have hmp_fst : MeasurePreserving Prod.fst μ π := ⟨measurable_fst, Measure.fst_compProd π P⟩
  have hmp_snd : MeasurePreserving Prod.snd μ π :=
    ⟨measurable_snd, by change μ.snd = π; rw [Measure.snd_compProd, hπ.def]⟩
  have hint : Integrable (fun p : 𝒳 × 𝒳 ↦ f p.1 * g p.2) μ :=
    (hf.comp_measurePreserving hmp_fst).integrable_mul (hg.comp_measurePreserving hmp_snd)
  have hint_swap : Integrable (fun p : 𝒳 × 𝒳 ↦ g p.1 * f p.2) μ :=
    (hg.comp_measurePreserving hmp_fst).integrable_mul (hf.comp_measurePreserving hmp_snd)
  have heq : ∫ p : 𝒳 × 𝒳, f p.1 * g p.2 ∂μ = ∫ p : 𝒳 × 𝒳, g p.1 * f p.2 ∂μ := by
    calc ∫ p : 𝒳 × 𝒳, f p.1 * g p.2 ∂μ
        = ∫ p : 𝒳 × 𝒳, f p.1 * g p.2 ∂(μ.map Prod.swap) := by rw [hswap]
      _ = ∫ p : 𝒳 × 𝒳, f p.2 * g p.1 ∂μ :=
          integral_map measurable_swap.aemeasurable (hswap ▸ hint).aestronglyMeasurable
      _ = ∫ p : 𝒳 × 𝒳, g p.1 * f p.2 ∂μ := integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  rw [Measure.integral_compProd hint, Measure.integral_compProd hint_swap] at heq
  simp_rw [integral_const_mul, ← Kernel.integralOp_apply] at heq
  simpa only [mul_comm] using heq.symm

end StationaryProj

section Operators

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]

private lemma ae_pow_of_ae_eq {P : Kernel 𝒳 𝒳} {π : Measure 𝒳}
    (hπ : P.Invariant π) {α : Type*} {f g : 𝒳 → α} (n : ℕ) (hfg : f =ᵐ[π] g) :
    ∀ᵐ x ∂π, f =ᵐ[(P ^ n) x] g := by
  let s : Set 𝒳 := {y | f y ≠ g y}
  have hs : MeasurableSet s := s.to_countable.measurableSet
  have hbind : ∫⁻ x, (P ^ n) x s ∂π = 0 := by
    rw [← Measure.bind_apply hs (P ^ n).aemeasurable, hπ.pow_comp n, ae_iff.mp hfg]
  exact ((lintegral_eq_zero_iff ((P ^ n).measurable_coe hs)).mp hbind).mono fun _ hx ↦
    ae_iff.mpr hx

private lemma integrable_coeFn_of_invariant {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} (hπ : P.Invariant π) (u : Lp ℂ 2 π) :
    ∀ᵐ x ∂π, Integrable (fun y ↦ u y) (P x) := by
  filter_upwards [ae_memLp_pow_apply hπ (memLp_lpRe u) 1,
    ae_memLp_pow_apply hπ (memLp_lpIm u) 1] with x hre him
  rw [pow_one] at hre him
  exact ((Complex.ofRealCLM.integrable_comp (hre.integrable one_le_two)).add
    ((Complex.ofRealCLM.integrable_comp (him.integrable one_le_two)).mul_const Complex.I)).congr
    (.of_forall fun y ↦ by simp [Complex.re_add_im])

private lemma markovOp_split_ae_eq {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    (hπ : P.Invariant π) (u : Lp ℂ 2 π) :
    (fun x ↦ ∫ y, u y ∂(P x)) =ᵐ[π]
      fun x ↦ (P.integralOp (lpRe u) x : ℂ) + Complex.I * (P.integralOp (lpIm u) x : ℂ) := by
  filter_upwards [integrable_coeFn_of_invariant hπ u] with x hx
  rw [← integral_re_add_im hx, mul_comm _ (RCLike.I : ℂ)]
  simp only [Kernel.integralOp_apply, RCLike.re_eq_complex_re, RCLike.im_eq_complex_im]; rfl

/-- For `u ∈ L²(π)` and an invariant Markov kernel `P`, `x ↦ ∫ y, u y ∂(P x)` lies in `L²(π)`. -/
theorem memLp_markovOp {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    (hπ : P.Invariant π) (u : Lp ℂ 2 π) : MemLp (fun x ↦ ∫ y, u y ∂(P x)) 2 π := by
  have hre := Complex.ofRealCLM.comp_memLp' (by
    simpa only [pow_one] using memLp_integralOp_pow hπ (memLp_lpRe u) 1)
  have him := (Complex.ofRealCLM.comp_memLp' (by
    simpa only [pow_one] using memLp_integralOp_pow hπ (memLp_lpIm u) 1)).const_mul Complex.I
  exact (hre.add him).ae_eq (markovOp_split_ae_eq hπ u).symm

private lemma norm_markovOp_toLp_le {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    (hπ : P.Invariant π) (u : Lp ℂ 2 π) :
    ‖(memLp_markovOp hπ u).toLp (fun x ↦ ∫ y, u y ∂(P x))‖ ≤ ‖u‖ := by
  set w : Lp ℂ 2 π := (memLp_markovOp hπ u).toLp (fun x ↦ ∫ y, u y ∂(P x))
  have hw_ae := (memLp_markovOp hπ u).coeFn_toLp.trans (markovOp_split_ae_eq hπ u)
  have hw_re : lpRe w =ᵐ[π] P.integralOp (lpRe u) :=
    hw_ae.mono fun _ hx ↦ by dsimp only [lpRe]; rw [hx]; simp
  have hw_im : lpIm w =ᵐ[π] P.integralOp (lpIm u) :=
    hw_ae.mono fun _ hx ↦ by dsimp only [lpIm]; rw [hx]; simp
  have h1 := integral_sq_integralOp_pow_le hπ (memLp_lpRe u) 1
  have h2 := integral_sq_integralOp_pow_le hπ (memLp_lpIm u) 1
  rw [pow_one] at h1 h2
  have hsq : ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_lp_eq w, norm_sq_lp_eq u,
      integral_congr_ae (hw_re.mono fun _ hx ↦ congrArg (· ^ 2) hx),
      integral_congr_ae (hw_im.mono fun _ hx ↦ congrArg (· ^ 2) hx)]
    exact add_le_add h1 h2
  exact (sq_le_sq₀ (norm_nonneg w) (norm_nonneg u)).mp hsq

/-- Bounded linear Markov transition operator `K : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π` lifting
`P.integralOp` to the complex Hilbert space `L²(π)`. -/
def markovOp (P : Kernel 𝒳 𝒳) [IsMarkovKernel P] (π : Measure 𝒳) (hπ : P.Invariant π) :
    Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_markovOp hπ u).toLp (fun x ↦ ∫ y, u y ∂(P x))
      map_add' := fun u v ↦ by
        refine Lp.ext ?_
        have hadd := ae_pow_of_ae_eq hπ 1
          ((Lp.coeFn_add u v).mono fun y hy ↦ by simpa only [Pi.add_apply] using hy)
        filter_upwards [(memLp_markovOp hπ (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_markovOp hπ u).toLp _) ((memLp_markovOp hπ v).toLp _),
          (memLp_markovOp hπ u).coeFn_toLp, (memLp_markovOp hπ v).coeFn_toLp, hadd,
          integrable_coeFn_of_invariant hπ u, integrable_coeFn_of_invariant hπ v]
          with x h1 h2 h3 h4 h5 hiu hiv
        rw [pow_one] at h5
        rw [h1, h2, Pi.add_apply, h3, h4, integral_congr_ae h5, integral_add hiu hiv]
      map_smul' := fun c u ↦ by
        refine Lp.ext ?_
        have hsmul := ae_pow_of_ae_eq hπ 1 ((Lp.coeFn_smul c u).mono fun _ hy ↦ by
          simpa only [Pi.smul_apply, smul_eq_mul] using hy)
        filter_upwards [(memLp_markovOp hπ (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_markovOp hπ u).toLp _),
          (memLp_markovOp hπ u).coeFn_toLp, hsmul] with x h1 h2 h3 h4
        rw [pow_one] at h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, smul_eq_mul, integral_congr_ae h4,
          integral_const_mul] }
    1 (fun u ↦ by rw [one_mul]; exact norm_markovOp_toLp_le hπ u)

/-- Definitional unfolding of `markovOp`. -/
theorem markovOp_def {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳} (hπ : P.Invariant π)
    (u : Lp ℂ 2 π) :
    markovOp P π hπ u = (memLp_markovOp hπ u).toLp (fun x ↦ ∫ y, u y ∂(P x)) := by rfl

/-- Real-and-imaginary-part a.e. representation of `markovOp P π hπ u`. -/
theorem markovOp_ae_eq {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳} (hπ : P.Invariant π)
    (u : Lp ℂ 2 π) :
    ∀ᵐ x ∂π, (markovOp P π hπ u) x =
      (P.integralOp (fun y ↦ (u y).re) x : ℂ) +
        Complex.I * (P.integralOp (fun y ↦ (u y).im) x : ℂ) := by
  rw [markovOp_def]; exact (memLp_markovOp hπ u).coeFn_toLp.trans (markovOp_split_ae_eq hπ u)

/-- Operator-norm contraction `‖markovOp P π hπ‖ ≤ 1`. -/
theorem norm_markovOp_le {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    (hπ : P.Invariant π) : ‖markovOp P π hπ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma integralOp_ae_congr {P : Kernel 𝒳 𝒳} {π : Measure 𝒳}
    (hπ : P.Invariant π) {f g : 𝒳 → ℝ} (hfg : f =ᵐ[π] g) :
    P.integralOp f =ᵐ[π] P.integralOp g := by
  filter_upwards [ae_pow_of_ae_eq hπ 1 hfg] with x hx
  rw [pow_one] at hx; rw [Kernel.integralOp_apply, Kernel.integralOp_apply, integral_congr_ae hx]

/-- Real-and-imaginary-part a.e. representation of `(markovOp P π hπ ^ j) u`. -/
theorem markovOp_pow_ae_eq {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    (hπ : P.Invariant π) (j : ℕ) (u : Lp ℂ 2 π) :
    ∀ᵐ x ∂π, ((markovOp P π hπ ^ j) u) x =
      ((P ^ j).integralOp (fun y ↦ (u y).re) x : ℂ) +
        Complex.I * ((P ^ j).integralOp (fun y ↦ (u y).im) x : ℂ) := by
  induction j with
  | zero =>
    filter_upwards with x
    rw [pow_zero, one_apply_eq_self, Kernel.integralOp_pow_zero P (measurable_of_countable _),
      Kernel.integralOp_pow_zero P (measurable_of_countable _), mul_comm Complex.I,
      Complex.re_add_im]
  | succ j ih =>
    have hre : lpRe ((markovOp P π hπ ^ j) u) =ᵐ[π] (P ^ j).integralOp (lpRe u) :=
      ih.mono fun _ hy ↦ by dsimp only [lpRe]; rw [hy]; simp
    have him : lpIm ((markovOp P π hπ ^ j) u) =ᵐ[π] (P ^ j).integralOp (lpIm u) :=
      ih.mono fun _ hy ↦ by dsimp only [lpIm]; rw [hy]; simp
    filter_upwards [markovOp_ae_eq hπ ((markovOp P π hπ ^ j) u), integralOp_ae_congr hπ hre,
      integralOp_ae_congr hπ him, ae_integralOp_pow_add_eq hπ (memLp_lpRe u) 1 j,
      ae_integralOp_pow_add_eq hπ (memLp_lpIm u) 1 j] with x hx h1 h2 hs1 hs2
    rw [pow_succ', mul_apply_eq_comp, hx, h1, h2]
    simpa only [pow_one] using
      congrArg₂ (fun a b : ℝ ↦ (a : ℂ) + Complex.I * (b : ℂ)) hs1.symm hs2.symm

/-- **Reversibility yields self-adjointness**: when `P.IsReversible π`, `markovOp P π hπ` is
self-adjoint on `Lp ℂ 2 π`. -/
theorem isSelfAdjoint_markovOp {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) (hrev : P.IsReversible π) :
    IsSelfAdjoint (markovOp P π hπ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  set K := markovOp P π hπ
  change ⟪K u, v⟫_ℂ = ⟪u, K v⟫_ℂ
  have hre_ae (w : Lp ℂ 2 π) : lpRe (K w) =ᵐ[π] P.integralOp (lpRe w) :=
    (markovOp_ae_eq hπ w).mono fun _ hx ↦ by dsimp only [K, lpRe]; rw [hx]; simp
  have him_ae (w : Lp ℂ 2 π) : lpIm (K w) =ᵐ[π] P.integralOp (lpIm w) :=
    (markovOp_ae_eq hπ w).mono fun _ hx ↦ by dsimp only [K, lpIm]; rw [hx]; simp
  have hinner_split (a b : Lp ℂ 2 π) :
      ⟪a, b⟫_ℂ =
        ((∫ x, lpRe a x * lpRe b x ∂π + ∫ x, lpIm a x * lpIm b x ∂π : ℝ) : ℂ) +
          Complex.I * ((∫ x, lpRe a x * lpIm b x ∂π - ∫ x, lpIm a x * lpRe b x ∂π : ℝ) : ℂ) := by
    have h1 : Integrable (fun x ↦ lpRe a x * lpRe b x) π :=
      (memLp_lpRe a).integrable_mul (memLp_lpRe b)
    have h2 : Integrable (fun x ↦ lpIm a x * lpIm b x) π :=
      (memLp_lpIm a).integrable_mul (memLp_lpIm b)
    have h3 : Integrable (fun x ↦ lpRe a x * lpIm b x) π :=
      (memLp_lpRe a).integrable_mul (memLp_lpIm b)
    have h4 : Integrable (fun x ↦ lpIm a x * lpRe b x) π :=
      (memLp_lpIm a).integrable_mul (memLp_lpRe b)
    rw [L2.inner_def, ← integral_re_add_im (L2.integrable_inner a b),
      show (RCLike.I : ℂ) = Complex.I from rfl, mul_comm _ Complex.I,
      ← integral_add h1 h2, ← integral_sub h3 h4]
    congr 1
    · congr 1; exact integral_congr_ae (.of_forall fun x ↦ by
        rw [RCLike.re_eq_complex_re]; dsimp only
        rw [RCLike.inner_apply' (𝕜 := ℂ), starRingEnd_apply]; simp [Complex.mul_re])
    · congr 1; congr 1; exact integral_congr_ae (.of_forall fun x ↦ by
        rw [RCLike.im_eq_complex_im]; dsimp only
        rw [RCLike.inner_apply' (𝕜 := ℂ), starRingEnd_apply]; simp [Complex.mul_im]; ring)
  have hint_pair {f g af bg : 𝒳 → ℝ} (hf : MemLp f 2 π) (hg : MemLp g 2 π)
      (haf : af =ᵐ[π] P.integralOp f) (hbg : bg =ᵐ[π] P.integralOp g) :
      ∫ x, af x * g x ∂π = ∫ x, f x * bg x ∂π := by
    rw [integral_congr_ae (haf.mono fun x hx ↦ congrArg (· * g x) hx),
      integral_congr_ae (hbg.mono fun x hx ↦ congrArg (f x * ·) hx)]
    exact integral_integralOp_mul_eq_of_isReversible hπ hrev hf hg
  rw [hinner_split (K u) v, hinner_split u (K v),
    hint_pair (memLp_lpRe u) (memLp_lpRe v) (hre_ae u) (hre_ae v),
    hint_pair (memLp_lpIm u) (memLp_lpIm v) (him_ae u) (him_ae v),
    hint_pair (memLp_lpRe u) (memLp_lpIm v) (hre_ae u) (him_ae v),
    hint_pair (memLp_lpIm u) (memLp_lpRe v) (him_ae u) (hre_ae v)]

private lemma markovOp_stationaryOneLp {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    markovOp P π hπ (stationaryOneLp π) = stationaryOneLp π := by
  refine Lp.ext ?_
  have hae : (stationaryOneLp π : 𝒳 → ℂ) =ᵐ[π] fun _ ↦ (1 : ℂ) := by
    have h := @indicatorConstLp_coeFn 𝒳 ℂ _ 2 π _ _ MeasurableSet.univ (measure_ne_top π univ) 1
    simpa only [stationaryOneLp_def, Set.indicator_univ] using h
  filter_upwards [(memLp_markovOp hπ _).coeFn_toLp, hae, ae_pow_of_ae_eq hπ 1 hae] with x h1 h2 h3
  rw [pow_one] at h3
  rw [markovOp_def, h1, integral_congr_ae h3, integral_const, probReal_univ, one_smul, h2]

/-- Absorption `K * Π = Π`. -/
theorem markovOp_mul_stationaryProj {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    markovOp P π hπ * stationaryProj π = stationaryProj π := by
  rw [stationaryProj_def, ContinuousLinearMap.mul_def, InnerProductSpace.comp_rankOne,
    markovOp_stationaryOneLp hπ]

/-- Absorption `Π * K = Π`. -/
theorem stationaryProj_mul_markovOp {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    stationaryProj π * markovOp P π hπ = stationaryProj π := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [mul_apply_eq_comp, stationaryProj_apply, stationaryProj_apply]
  refine congrArg (fun c : ℂ ↦ c • stationaryOneLp π) ?_
  rw [← integral_re_add_im ((Lp.memLp _).integrable one_le_two),
    ← integral_re_add_im ((Lp.memLp u).integrable one_le_two)]
  simp_rw [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im]
  have hre_ae : lpRe (markovOp P π hπ u) =ᵐ[π] P.integralOp (lpRe u) :=
    (markovOp_ae_eq hπ u).mono fun _ hx ↦ by dsimp only [lpRe]; rw [hx]; simp
  have him_ae : lpIm (markovOp P π hπ u) =ᵐ[π] P.integralOp (lpIm u) :=
    (markovOp_ae_eq hπ u).mono fun _ hx ↦ by dsimp only [lpIm]; rw [hx]; simp
  rw [show ∫ x, lpRe (markovOp P π hπ u) x ∂π = ∫ x, lpRe u x ∂π by
        rw [integral_congr_ae hre_ae]
        simpa only [pow_one] using integral_integralOp_pow_eq hπ (memLp_lpRe u) 1,
      show ∫ x, lpIm (markovOp P π hπ u) x ∂π = ∫ x, lpIm u x ∂π by
        rw [integral_congr_ae him_ae]
        simpa only [pow_one] using integral_integralOp_pow_eq hπ (memLp_lpIm u) 1]

/-- Centered Markov operator `K₀ = K - Π` on `Lp ℂ 2 π`. -/
def centeredMarkovOp (P : Kernel 𝒳 𝒳) [IsMarkovKernel P] (π : Measure 𝒳)
    [IsProbabilityMeasure π] (hπ : P.Invariant π) : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π :=
  markovOp P π hπ - stationaryProj π

/-- Definitional unfolding of `centeredMarkovOp`. -/
theorem centeredMarkovOp_def {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    centeredMarkovOp P π hπ = markovOp P π hπ - stationaryProj π := by rfl

/-- Power identity `(K - Π)^{j + 1} = K^{j + 1} - Π` for all `j : ℕ`. -/
theorem centeredMarkovOp_pow_succ {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) (j : ℕ) :
    centeredMarkovOp P π hπ ^ (j + 1) = markovOp P π hπ ^ (j + 1) - stationaryProj π := by
  set K := markovOp P π hπ; set Pproj := stationaryProj π
  have hKP : K * Pproj = Pproj := markovOp_mul_stationaryProj hπ
  have hPK : Pproj * K = Pproj := stationaryProj_mul_markovOp hπ
  have hPP : Pproj * Pproj = Pproj := by rw [← sq]; exact stationaryProj_sq π
  have hKpowP (n : ℕ) : K ^ (n + 1) * Pproj = Pproj := by
    induction n with
    | zero => simpa only [zero_add, pow_one] using hKP
    | succ n ih => rw [pow_succ, mul_assoc, hKP, ih]
  induction j with
  | zero => rw [zero_add, pow_one, pow_one, centeredMarkovOp_def]
  | succ j ih =>
    rw [pow_succ, ih, centeredMarkovOp_def, sub_mul, mul_sub, mul_sub, ← pow_succ, hKpowP, hPK,
      hPP]; abel

/-- Self-adjointness of `centeredMarkovOp P π hπ` under reversibility. -/
theorem isSelfAdjoint_centeredMarkovOp {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) (hrev : P.IsReversible π) :
    IsSelfAdjoint (centeredMarkovOp P π hπ) :=
  (isSelfAdjoint_markovOp hπ hrev).sub (isSelfAdjoint_stationaryProj π)

/-- Commutation `Commute (centeredMarkovOp P π hπ) (markovOp P π hπ)`. -/
theorem commute_centeredMarkovOp_markovOp {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    Commute (centeredMarkovOp P π hπ) (markovOp P π hπ) := by
  rw [centeredMarkovOp_def]
  exact (Commute.refl _).sub_left
    ((stationaryProj_mul_markovOp hπ).trans (markovOp_mul_stationaryProj hπ).symm)

end Operators

/-! ### 2. Geometric Operator-Norm Decay and Fundamental Operator Z -/

section FundamentalSeries

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]

private lemma centeredMarkovOp_pow_succ_ae_eq {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) (j : ℕ) (u : Lp ℂ 2 π) :
    ∀ᵐ x ∂π, ((centeredMarkovOp P π hπ ^ (j + 1)) u) x =
      (((P ^ (j + 1)).integralOp (lpRe u) x - ∫ z, lpRe u z ∂π : ℝ) : ℂ) +
        Complex.I * (((P ^ (j + 1)).integralOp (lpIm u) x - ∫ z, lpIm u z ∂π : ℝ) : ℂ) := by
  have hpi_int : ((∫ x, lpRe u x ∂π : ℝ) : ℂ) + Complex.I * ((∫ x, lpIm u x ∂π : ℝ) : ℂ) =
      ∫ x, u x ∂π := by
    rw [← integral_re_add_im ((Lp.memLp u).integrable one_le_two),
      show (RCLike.I : ℂ) = Complex.I from rfl, mul_comm _ Complex.I]; rfl
  have hsub : ((centeredMarkovOp P π hπ ^ (j + 1)) u : 𝒳 → ℂ) =ᵐ[π]
      fun x ↦ ((markovOp P π hπ ^ (j + 1)) u) x - (stationaryProj π u) x := by
    rw [show (centeredMarkovOp P π hπ ^ (j + 1)) u =
        (markovOp P π hπ ^ (j + 1)) u - stationaryProj π u from
      congrArg (· u) (centeredMarkovOp_pow_succ hπ j)]
    exact Lp.coeFn_sub _ _
  have hproj : (stationaryProj π u : 𝒳 → ℂ) =ᵐ[π] fun _ ↦ ∫ z, u z ∂π := by
    rw [stationaryProj_apply, stationaryOneLp_def]
    have hcoe := @indicatorConstLp_coeFn 𝒳 ℂ _ 2 π _ _ MeasurableSet.univ
      (measure_ne_top π univ) (1 : ℂ)
    have hsm := Lp.coeFn_smul (∫ z, u z ∂π)
      (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top π univ) (1 : ℂ))
    filter_upwards [hsm, hcoe] with x h1 h2
    rw [h1, Pi.smul_apply, h2, Set.indicator_univ, smul_eq_mul, mul_one]
  filter_upwards [hsub, markovOp_pow_ae_eq hπ (j + 1) u, hproj] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, ← hpi_int]
  dsimp only [lpRe, lpIm]
  simp only [Complex.ofReal_sub]
  ring

/-- Geometric operator-norm bound `‖(K - Π)^{j + 1}‖ ≤ √(2C) (√ρ)^{j + 1}` from a pointwise
total-variation bound `tvDist ((P ^ n) x) π ≤ C * ρ ^ n`. -/
theorem norm_centeredMarkovOp_pow_succ_le_of_tvDist {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {C ρ : ℝ} (hC : 0 ≤ C)
    (hρ0 : 0 ≤ ρ) (htv : ∀ (n : ℕ) (x : 𝒳), tvDist ((P ^ n) x) π ≤ C * ρ ^ n) (j : ℕ) :
    ‖centeredMarkovOp P π hπ ^ (j + 1)‖ ≤ Real.sqrt (2 * C) * (Real.sqrt ρ) ^ (j + 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)) fun u ↦ ?_
  set w : Lp ℂ 2 π := (centeredMarkovOp P π hπ ^ (j + 1)) u
  have hw_ae := centeredMarkovOp_pow_succ_ae_eq hπ j u
  have hw_re : lpRe w =ᵐ[π] fun x ↦ (P ^ (j + 1)).integralOp (lpRe u) x - ∫ z, lpRe u z ∂π :=
    hw_ae.mono fun _ hx ↦ by dsimp only [lpRe]; rw [hx]; simp
  have hw_im : lpIm w =ᵐ[π] fun x ↦ (P ^ (j + 1)).integralOp (lpIm u) x - ∫ z, lpIm u z ∂π :=
    hw_ae.mono fun _ hx ↦ by dsimp only [lpIm]; rw [hx]; simp
  have h1 := integral_sq_integralOp_pow_sub_le_of_tvDist hπ hC hρ0 htv (memLp_lpRe u) (j + 1)
  have h2 := integral_sq_integralOp_pow_sub_le_of_tvDist hπ hC hρ0 htv (memLp_lpIm u) (j + 1)
  have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt (2 * C) * (Real.sqrt ρ) ^ (j + 1) * ‖u‖) ^ 2 := by
    rw [norm_sq_lp_eq w, integral_congr_ae (hw_re.mono fun _ hx ↦ congrArg (· ^ 2) hx),
      integral_congr_ae (hw_im.mono fun _ hx ↦ congrArg (· ^ 2) hx)]
    calc _ ≤ 2 * C * ρ ^ (j + 1) * ∫ z, lpRe u z ^ 2 ∂π +
            2 * C * ρ ^ (j + 1) * ∫ z, lpIm u z ^ 2 ∂π := add_le_add h1 h2
      _ = 2 * C * ρ ^ (j + 1) * ‖u‖ ^ 2 := by rw [← mul_add, ← norm_sq_lp_eq u]
      _ = (Real.sqrt (2 * C) * (Real.sqrt ρ) ^ (j + 1) * ‖u‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (j + 1) 2,
            pow_mul, Real.sq_sqrt hρ0]
  exact (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp hsq

/-- Uniform geometric operator-norm bound `‖(K - Π)^j‖ ≤ M * r^j` for all `j : ℕ` under uniform
ergodicity. -/
theorem norm_centeredMarkovOp_pow_le {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) :
    ∃ M > (0 : ℝ), ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ j : ℕ, ‖centeredMarkovOp P π hπ ^ j‖ ≤ M * r ^ j := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  refine ⟨max 1 (Real.sqrt (2 * C)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    Real.sqrt ρ, Real.sqrt_nonneg ρ, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hρ1), ?_⟩
  intro j
  cases j with
  | zero =>
    rw [pow_zero, pow_zero, mul_one, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_left _ _)
  | succ j =>
    exact (norm_centeredMarkovOp_pow_succ_le_of_tvDist hπ hC.le hρ0 htv j).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (Real.sqrt_nonneg ρ) _))

/-- Summability of the Neumann series `∑' j, (K - Π) ^ j` in operator norm. -/
theorem summable_centeredMarkovOp_pow {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) :
    Summable fun j : ℕ ↦ centeredMarkovOp P π hπ ^ j := by
  obtain ⟨M, _, r, hr0, hr1, hbd⟩ := norm_centeredMarkovOp_pow_le hP hπ
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left M) hbd

/-- Fundamental operator `Z = ∑' j : ℕ, (K - Π)^j` on `Lp ℂ 2 π`. -/
def fundamentalOp (P : Kernel 𝒳 𝒳) [IsMarkovKernel P] (π : Measure 𝒳) [IsProbabilityMeasure π]
    (hπ : P.Invariant π) : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π :=
  ∑' j : ℕ, centeredMarkovOp P π hπ ^ j

/-- Definitional unfolding of `fundamentalOp`. -/
theorem fundamentalOp_def {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    fundamentalOp P π hπ = ∑' j : ℕ, centeredMarkovOp P π hπ ^ j := by rfl

/-- Self-adjointness of `fundamentalOp P π hπ` under reversibility. -/
theorem isSelfAdjoint_fundamentalOp {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) (hrev : P.IsReversible π) :
    IsSelfAdjoint (fundamentalOp P π hπ) := by
  have hK₀ := isSelfAdjoint_centeredMarkovOp hπ hrev
  rw [fundamentalOp_def, IsSelfAdjoint, tsum_star]
  exact tsum_congr fun j ↦ (hK₀.pow j).star_eq

/-- Commutation `Commute (fundamentalOp P π hπ) (markovOp P π hπ)`. -/
theorem commute_fundamentalOp_markovOp {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    Commute (fundamentalOp P π hπ) (markovOp P π hπ) := by
  rw [fundamentalOp_def]
  exact Commute.tsum_left _ fun j ↦ (commute_centeredMarkovOp_markovOp hπ).pow_left j

end FundamentalSeries

/-! ### 3. Positivity of 2Z - I, I - K², and Their Product -/

section Positivity

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]

private def lagCov0 (P : Kernel 𝒳 𝒳) (π : Measure 𝒳) (f : 𝒳 → ℝ) (i : ℕ) : ℝ :=
  (∑' y : 𝒳, ∑' z : 𝒳, π.real {y} * ((P ^ (i + 1)) y).real {z} * f y * f z) -
    (∫ y, f y ∂π) ^ 2

private lemma integral_mul_integralOp_pow_sub_eq {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {f : 𝒳 → ℝ}
    (hf : MemLp f 2 π) (i : ℕ) :
    ∫ y, f y * ((P ^ (i + 1)).integralOp f y - ∫ w, f w ∂π) ∂π = lagCov0 P π f i := by
  have hcan : IsMarkovScheme (fun n (ω : ℕ → 𝒳) ↦ ω (n - 1)) π P (markovChainLaw π P) :=
    isMarkovScheme_iff.mpr ProbabilityTheory.HasLaw.id
  have htsum := (cov_lookAheadContrib_fun_eq_tsum_of_le hπ hcan hf 0 0 (i := 1) (j := i + 2)
    le_rfl (Nat.le_add_left 1 _)).2
  have hint := cov_lookAheadContrib_fun_eq_integral_of_le hπ hcan hf 0 0 (i := 1) (j := i + 2)
    le_rfl (Nat.le_add_left 1 _)
  rw [show i + 2 - 1 = i + 1 by omega] at htsum hint; rw [zero_add] at hint
  simp_rw [Kernel.integralOp_pow_zero P (measurable_of_countable f)] at htsum hint
  have hint1 : Integrable (fun y ↦ f y * (P ^ (i + 1)).integralOp f y) π :=
    hf.integrable_mul (memLp_integralOp_pow hπ hf (i + 1))
  have hint2 : Integrable (fun y ↦ f y * ∫ w, f w ∂π) π := (hf.integrable one_le_two).mul_const _
  simp_rw [mul_sub]
  rw [integral_sub hint1 hint2, integral_mul_const, ← sq, ← hint, htsum]; rfl

private lemma asymptoticVarFun_zero_eq_integral {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {f : 𝒳 → ℝ}
    (hf : MemLp f 2 π) :
    asymptoticVarFun P π 0 f + (∫ y, f y ∂π) ^ 2 =
      ∫ y, f y ^ 2 ∂π +
        2 * ∑' i : ℕ, ∫ y, f y * ((P ^ (i + 1)).integralOp f y - ∫ w, f w ∂π) ∂π := by
  have hsq : (∑' y : 𝒳, π.real {y} * f y ^ 2) = ∫ y, f y ^ 2 ∂π := by
    rw [integral_countable hf.integrable_sq]; rfl
  rw [asymptoticVarFun_def]
  simp_rw [Kernel.integralOp_pow_zero P (measurable_of_countable f),
    integral_mul_integralOp_pow_sub_eq hπ hf, lagCov0]
  rw [hsq]; ring

private lemma re_inner_centeredMarkovOp_pow_succ_eq {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) (u : Lp ℂ 2 π) (j : ℕ) :
    Complex.re ⟪u, (centeredMarkovOp P π hπ ^ (j + 1)) u⟫_ℂ =
      lagCov0 P π (lpRe u) j + lagCov0 P π (lpIm u) j := by
  set w : Lp ℂ 2 π := (centeredMarkovOp P π hπ ^ (j + 1)) u
  have hi_re : Integrable (fun y ↦ lpRe u y *
      ((P ^ (j + 1)).integralOp (lpRe u) y - ∫ z, lpRe u z ∂π)) π :=
    (memLp_lpRe u).integrable_mul
      ((memLp_integralOp_pow hπ (memLp_lpRe u) (j + 1)).sub (memLp_const _))
  have hi_im : Integrable (fun y ↦ lpIm u y *
      ((P ^ (j + 1)).integralOp (lpIm u) y - ∫ z, lpIm u z ∂π)) π :=
    (memLp_lpIm u).integrable_mul
      ((memLp_integralOp_pow hπ (memLp_lpIm u) (j + 1)).sub (memLp_const _))
  rw [L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner u w),
    ← integral_mul_integralOp_pow_sub_eq hπ (memLp_lpRe u) j,
    ← integral_mul_integralOp_pow_sub_eq hπ (memLp_lpIm u) j, ← integral_add hi_re hi_im]
  refine integral_congr_ae ((centeredMarkovOp_pow_succ_ae_eq hπ j u).mono fun y hy ↦ ?_)
  dsimp only; rw [RCLike.inner_apply' (𝕜 := ℂ), starRingEnd_apply, hy]; simp [Complex.mul_re]

/-- Exact quadratic-form identity relating `Complex.re ⟪u, (2 • Z - 1) u⟫_ℂ` to
`asymptoticVarFun` on the real and imaginary parts of `u`. -/
theorem re_inner_two_nsmul_fundamentalOp_sub_one_eq {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π)
    (u : Lp ℂ 2 π) :
    Complex.re ⟪u, (2 • fundamentalOp P π hπ - 1 : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π) u⟫_ℂ =
      asymptoticVarFun P π 0 (fun y ↦ (u y).re) + (∫ y, (u y).re ∂π) ^ 2 +
        asymptoticVarFun P π 0 (fun y ↦ (u y).im) + (∫ y, (u y).im ∂π) ^ 2 := by
  set K₀ := centeredMarkovOp P π hπ
  set Z := fundamentalOp P π hπ
  have hs := summable_centeredMarkovOp_pow hP hπ
  have hs_shift : Summable fun j : ℕ ↦ K₀ ^ (j + 1) := hs.comp_injective Nat.succ_injective
  have hs_vec : Summable fun j : ℕ ↦ (K₀ ^ (j + 1)) u := by
    obtain ⟨M, _, r, hr0, hr1, hbd⟩ := norm_centeredMarkovOp_pow_le hP hπ
    have hg : Summable fun j : ℕ ↦ (M * ‖u‖) * r ^ (j + 1) :=
      ((summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective).mul_left _
    refine Summable.of_norm_bounded hg fun j ↦ ?_
    calc ‖(K₀ ^ (j + 1)) u‖ ≤ ‖K₀ ^ (j + 1)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ u
      _ ≤ (M * r ^ (j + 1)) * ‖u‖ := mul_le_mul_of_nonneg_right (hbd (j + 1)) (norm_nonneg u)
      _ = (M * ‖u‖) * r ^ (j + 1) := by ring
  have hZ_split : (2 • Z - 1 : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π) u =
      u + 2 • ∑' j : ℕ, (K₀ ^ (j + 1)) u := by
    have hZ0 : Z = 1 + ∑' j : ℕ, K₀ ^ (j + 1) := by
      dsimp only [Z]; rw [fundamentalOp_def, hs.tsum_eq_zero_add, pow_zero]
    have h2Z1 : (2 • Z - 1 : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π) = 1 + 2 • ∑' j : ℕ, K₀ ^ (j + 1) := by
      rw [hZ0, two_nsmul, two_nsmul]; abel
    rw [h2Z1, add_apply, one_apply_eq_self, smul_apply, tsum_apply hs_shift]
  have hinner_split :
      Complex.re ⟪u, (2 • Z - 1 : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π) u⟫_ℂ =
        ‖u‖ ^ 2 + 2 * ∑' j : ℕ, Complex.re ⟪u, (K₀ ^ (j + 1)) u⟫_ℂ := by
    have hts : ⟪u, ∑' j : ℕ, (K₀ ^ (j + 1)) u⟫_ℂ = ∑' j : ℕ, ⟪u, (K₀ ^ (j + 1)) u⟫_ℂ :=
      (innerSL ℂ u).map_tsum hs_vec
    have hre_ts : (∑' j : ℕ, ⟪u, (K₀ ^ (j + 1)) u⟫_ℂ).re =
        ∑' j : ℕ, (⟪u, (K₀ ^ (j + 1)) u⟫_ℂ).re :=
      Complex.reCLM.map_tsum ((innerSL ℂ u).summable hs_vec)
    rw [hZ_split, inner_add_right, Complex.add_re,
      show (⟪u, u⟫_ℂ).re = RCLike.re ⟪u, u⟫_ℂ from rfl, inner_self_eq_norm_sq (𝕜 := ℂ),
      two_nsmul, inner_add_right, hts, Complex.add_re, ← two_mul, hre_ts]
  have hs_re : Summable (lagCov0 P π (lpRe u)) := by
    have h := summable_asymptoticVarFun_series hP hπ (memLp_lpRe u) 0
    simp only [Kernel.integralOp_pow_zero P (measurable_of_countable _)] at h
    exact h
  have hs_im : Summable (lagCov0 P π (lpIm u)) := by
    have h := summable_asymptoticVarFun_series hP hπ (memLp_lpIm u) 0
    simp only [Kernel.integralOp_pow_zero P (measurable_of_countable _)] at h
    exact h
  rw [hinner_split, norm_sq_lp_eq u]
  dsimp only [K₀]
  simp_rw [re_inner_centeredMarkovOp_pow_succ_eq hπ u]
  rw [hs_re.tsum_add hs_im]
  have hid (f : 𝒳 → ℝ) (hf : MemLp f 2 π) :
      (∫ x, f x ^ 2 ∂π) + 2 * ∑' j : ℕ, lagCov0 P π f j =
        asymptoticVarFun P π 0 f + (∫ y, f y ∂π) ^ 2 := by
    rw [asymptoticVarFun_zero_eq_integral hπ hf]
    simp_rw [integral_mul_integralOp_pow_sub_eq hπ hf]
  have hre_id := hid (lpRe u) (memLp_lpRe u)
  have him_id := hid (lpIm u) (memLp_lpIm u)
  linarith

/-- Positivity `0 ≤ 2 • fundamentalOp P π hπ - 1` in the Loewner C⋆-order. -/
theorem two_nsmul_fundamentalOp_sub_one_nonneg {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π)
    (hrev : P.IsReversible π) :
    0 ≤ 2 • fundamentalOp P π hπ - 1 := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  have hZ := isSelfAdjoint_fundamentalOp hπ hrev
  have hsa : IsSelfAdjoint (2 • fundamentalOp P π hπ - 1) := by
    rw [two_nsmul]; exact (hZ.add hZ).sub (IsSelfAdjoint.one _)
  refine ⟨hsa, fun u ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm, RCLike.re_eq_complex_re,
    re_inner_two_nsmul_fundamentalOp_sub_one_eq hP hπ u]
  have hre := asymptoticVarFun_nonneg hP hπ (memLp_lpRe u) 0
  have him := asymptoticVarFun_nonneg hP hπ (memLp_lpIm u) 0
  positivity

/-- Positivity `0 ≤ 1 - markovOp P π hπ ^ 2` in the Loewner C⋆-order. -/
theorem one_sub_markovOp_sq_nonneg {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) (hrev : P.IsReversible π) :
    0 ≤ 1 - markovOp P π hπ ^ 2 := by
  set K := markovOp P π hπ
  have hK := isSelfAdjoint_markovOp hπ hrev
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨(IsSelfAdjoint.one _).sub (hK.pow 2), fun u ↦ ?_⟩
  have hsymm : ⟪K (K u), u⟫_ℂ = ⟪K u, K u⟫_ℂ := hK.isSymmetric (K u) u
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, one_apply_eq_self, sq,
    mul_apply_eq_comp, inner_sub_left, map_sub, hsymm, inner_self_eq_norm_sq (𝕜 := ℂ),
    inner_self_eq_norm_sq (𝕜 := ℂ), sub_nonneg]
  have hle : ‖K u‖ ≤ ‖u‖ :=
    (ContinuousLinearMap.le_opNorm K u).trans (mul_le_of_le_one_left (norm_nonneg u)
      (norm_markovOp_le hπ))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle

private lemma clm_commute_mul_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hcomm : Commute A B) : 0 ≤ A * B :=
  hcomm.mul_nonneg hA hB

/-- Positivity `0 ≤ (2 • Z - 1) * (1 - K ^ 2)` via `Commute.mul_nonneg`. -/
theorem two_nsmul_fundamentalOp_sub_one_mul_one_sub_markovOp_sq_nonneg
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) (hrev : P.IsReversible π) :
    0 ≤ (2 • fundamentalOp P π hπ - 1) * (1 - markovOp P π hπ ^ 2) := by
  have hZK := commute_fundamentalOp_markovOp hπ
  have hcomm_TK : Commute (2 • fundamentalOp P π hπ - 1) (markovOp P π hπ) := by
    rw [two_nsmul]; exact (hZK.add_left hZK).sub_left (Commute.one_left _)
  have hcomm : Commute (2 • fundamentalOp P π hπ - 1) (1 - markovOp P π hπ ^ 2) :=
    (Commute.one_right _).sub_right (hcomm_TK.pow_right 2)
  exact clm_commute_mul_nonneg (two_nsmul_fundamentalOp_sub_one_nonneg hP hπ hrev)
    (one_sub_markovOp_sq_nonneg hπ hrev) hcomm

end Positivity

/-! ### 4. Hilbert-Basis Trace Representation and Theorem 2.1 (Part 2) -/

section TraceAndTheorem2_1

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]

/-- Singleton indicator vector `b_x = 1_{x}` in `Lp ℂ 2 π`. -/
def basisVecLp (π : Measure 𝒳) [IsProbabilityMeasure π] (x : 𝒳) : Lp ℂ 2 π :=
  indicatorConstLp 2 (measurableSet_singleton x) (measure_ne_top π {x}) (1 : ℂ)

omit [Countable 𝒳] in
/-- Definitional unfolding of `basisVecLp`. -/
theorem basisVecLp_def (π : Measure 𝒳) [IsProbabilityMeasure π] (x : 𝒳) :
    basisVecLp π x =
      indicatorConstLp 2 (measurableSet_singleton x) (measure_ne_top π {x}) (1 : ℂ) := by rfl

/-- Normalized Hilbert-basis vector `e_x = π(x)^{-1/2} 1_{x}` in `Lp ℂ 2 π` (zero when
`π {x} = 0`). -/
def normalizedBasisLp (π : Measure 𝒳) [IsProbabilityMeasure π] (x : 𝒳) : Lp ℂ 2 π :=
  ((Real.sqrt (π.real {x}))⁻¹ : ℂ) • basisVecLp π x

omit [Countable 𝒳] in
/-- Definitional unfolding of `normalizedBasisLp`. -/
theorem normalizedBasisLp_def (π : Measure 𝒳) [IsProbabilityMeasure π] (x : 𝒳) :
    normalizedBasisLp π x = ((Real.sqrt (π.real {x}))⁻¹ : ℂ) • basisVecLp π x := by rfl

private lemma asymptoticVarFun_zero_congr_ae {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {f g : 𝒳 → ℝ}
    (hf : MemLp f 2 π) (hg : MemLp g 2 π) (hfg : f =ᵐ[π] g) :
    asymptoticVarFun P π 0 f = asymptoticVarFun P π 0 g := by
  have hint_eq : ∫ y, f y ∂π = ∫ y, g y ∂π := integral_congr_ae hfg
  have hsq_eq : ∫ y, f y ^ 2 ∂π = ∫ y, g y ^ 2 ∂π :=
    integral_congr_ae (hfg.mono fun y hy ↦ by dsimp only; rw [hy])
  have hterm (i : ℕ) :
      ∫ y, f y * ((P ^ (i + 1)).integralOp f y - ∫ w, f w ∂π) ∂π =
        ∫ y, g y * ((P ^ (i + 1)).integralOp g y - ∫ w, g w ∂π) ∂π := by
    have hae_op : (P ^ (i + 1)).integralOp f =ᵐ[π] (P ^ (i + 1)).integralOp g :=
      (ae_pow_of_ae_eq hπ (i + 1) hfg).mono fun _ hy ↦ by
        rw [Kernel.integralOp_apply, Kernel.integralOp_apply, integral_congr_ae hy]
    refine integral_congr_ae ((hfg.and hae_op).mono fun _ ⟨h1, h2⟩ ↦ ?_)
    dsimp only; rw [h1, h2, hint_eq]
  have hf_eq := asymptoticVarFun_zero_eq_integral hπ hf
  have hg_eq := asymptoticVarFun_zero_eq_integral hπ hg
  simp_rw [hterm] at hf_eq; rw [hint_eq, hsq_eq] at hf_eq; linarith

/-- Pointwise quadratic-form representation of `asymptoticVarPt P π k x` on `basisVecLp π x`. -/
theorem asymptoticVarPt_eq_re_inner {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π)
    (k : ℕ) (x : 𝒳) :
    asymptoticVarPt P π k x =
      Complex.re ⟪(markovOp P π hπ ^ k) (basisVecLp π x),
          (2 • fundamentalOp P π hπ - 1 : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π)
            ((markovOp P π hπ ^ k) (basisVecLp π x))⟫_ℂ - π.real {x} ^ 2 := by
  set u : Lp ℂ 2 π := (markovOp P π hπ ^ k) (basisVecLp π x)
  let fx : 𝒳 → ℝ := ({x} : Set 𝒳).indicator 1
  have hfx_mem : MemLp fx 2 π :=
    MemLp.of_bound (measurable_const.indicator (measurableSet_singleton x)).aestronglyMeasurable 1
      (.of_forall fun y ↦ by by_cases hy : y = x <;> simp [fx, hy])
  have hbx_ae : (basisVecLp π x : 𝒳 → ℂ) =ᵐ[π] ({x} : Set 𝒳).indicator (1 : 𝒳 → ℂ) := by
    rw [basisVecLp_def]; exact indicatorConstLp_coeFn
  have hbx_re : lpRe (basisVecLp π x) =ᵐ[π] fx := hbx_ae.mono fun y hy ↦ by
    dsimp only [lpRe, fx]; rw [hy]; by_cases hyx : y = x <;> simp [hyx]
  have hbx_im : lpIm (basisVecLp π x) =ᵐ[π] 0 := hbx_ae.mono fun y hy ↦ by
    dsimp only [lpIm]; rw [hy]; by_cases hyx : y = x <;> simp [hyx]
  have hPow_re : (P ^ k).integralOp (lpRe (basisVecLp π x)) =ᵐ[π] (P ^ k).integralOp fx :=
    (ae_pow_of_ae_eq hπ k hbx_re).mono fun _ hy ↦ by
      rw [Kernel.integralOp_apply, Kernel.integralOp_apply, integral_congr_ae hy]
  have hPow_im : (P ^ k).integralOp (lpIm (basisVecLp π x)) =ᵐ[π] 0 :=
    (ae_pow_of_ae_eq hπ k hbx_im).mono fun _ hy ↦ by
      rw [Kernel.integralOp_apply, integral_congr_ae hy]; simp
  have hu_re : lpRe u =ᵐ[π] (P ^ k).integralOp fx :=
    ((markovOp_pow_ae_eq hπ k (basisVecLp π x)).and hPow_re).mono fun _ ⟨h1, h2⟩ ↦ by
      dsimp only [lpRe]; rw [h1]; simpa using h2
  have hu_im : lpIm u =ᵐ[π] 0 :=
    ((markovOp_pow_ae_eq hπ k (basisVecLp π x)).and hPow_im).mono fun _ ⟨h1, h2⟩ ↦ by
      dsimp only [lpIm]; rw [h1]; simpa using h2
  have him_int : ∫ y, lpIm u y ∂π = 0 := by rw [integral_congr_ae hu_im]; simp
  have him_var : asymptoticVarFun P π 0 (lpIm u) = 0 := by
    rw [asymptoticVarFun_zero_congr_ae hπ (memLp_lpIm u) (memLp_const 0) hu_im]
    simp [asymptoticVarFun_def]
  have hre_int : ∫ y, lpRe u y ∂π = π.real {x} := by
    rw [integral_congr_ae hu_re, integral_integralOp_pow_eq hπ hfx_mem k]
    exact integral_indicator_one (measurableSet_singleton x)
  have hre_var : asymptoticVarFun P π 0 (lpRe u) = asymptoticVarPt P π k x := by
    rw [asymptoticVarFun_zero_congr_ae hπ (memLp_lpRe u) (memLp_integralOp_pow hπ hfx_mem k)
        hu_re, asymptoticVarPt_eq_asymptoticVarFun_indicator hπ k x, asymptoticVarFun_def,
      asymptoticVarFun_def, integral_integralOp_pow_eq hπ hfx_mem k]
    simp_rw [Kernel.integralOp_pow_zero P (measurable_of_countable _)]; rfl
  rw [re_inner_two_nsmul_fundamentalOp_sub_one_eq hP hπ u, hre_var, hre_int, him_var, him_int]
  ring

/-- Normalized Hilbert-basis trace term (`eq:totalvariance:from:clt` pointwise form):
`σ_k^2(x) = Re ⟪e_x, K^k (2Z - I) K^k (π(x) • e_x)⟫ - π(x)^2`. -/
theorem asymptoticVarPt_eq_re_inner_normalized {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π)
    (hrev : P.IsReversible π) (k : ℕ) (x : 𝒳) :
    asymptoticVarPt P π k x =
      Complex.re ⟪normalizedBasisLp π x,
          (markovOp P π hπ ^ k * (2 • fundamentalOp P π hπ - 1) * markovOp P π hπ ^ k :
              Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π)
            ((π.real {x} : ℂ) • normalizedBasisLp π x)⟫_ℂ - π.real {x} ^ 2 := by
  set K := markovOp P π hπ
  set T := (2 • fundamentalOp P π hπ - 1 : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π)
  have hK := isSelfAdjoint_markovOp hπ hrev
  rw [asymptoticVarPt_eq_re_inner hP hπ k x]
  congr 1
  by_cases hx : π.real {x} = 0
  · have hpi0 : π {x} = 0 := ((ENNReal.toReal_eq_zero_iff _).mp hx).resolve_right
      (measure_ne_top π {x})
    have hbx0 : basisVecLp π x = 0 := by
      refine Lp.ext ?_
      have hae := @indicatorConstLp_coeFn 𝒳 ℂ _ 2 π _ _ (measurableSet_singleton x)
        (measure_ne_top π {x}) 1
      have h0 : ({x} : Set 𝒳).indicator (fun _ ↦ (1 : ℂ)) =ᵐ[π] fun _ ↦ (0 : ℂ) := by
        change ∀ᵐ y ∂π, _; rw [ae_iff]
        exact measure_mono_null (fun y hy ↦ by by_contra hyx; simp [hyx] at hy) hpi0
      exact (hae.trans h0).trans (Lp.coeFn_zero ℂ 2 π).symm
    simp [normalizedBasisLp_def, hbx0]
  · have hx_pos : 0 < π.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hx)
    have hsqrt_ne : Real.sqrt (π.real {x}) ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    have hadj : ⟪normalizedBasisLp π x, (K ^ k * T * K ^ k : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π)
        ((π.real {x} : ℂ) • normalizedBasisLp π x)⟫_ℂ =
        ⟪(K ^ k) (normalizedBasisLp π x),
          T ((K ^ k) ((π.real {x} : ℂ) • normalizedBasisLp π x))⟫_ℂ :=
      ((hK.pow k).isSymmetric _ _).symm
    have hnorm_fac :
        (Real.sqrt (π.real {x}))⁻¹ * (π.real {x} * (Real.sqrt (π.real {x}))⁻¹) = 1 := by
      field_simp [hsqrt_ne]; rw [Real.sq_sqrt hx_pos.le]
    rw [hadj, normalizedBasisLp_def]
    simp only [ContinuousLinearMap.map_smul]
    rw [smul_smul, inner_smul_left, inner_smul_right, ← Complex.ofReal_inv, starRingEnd_apply,
      Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, hnorm_fac, Complex.ofReal_one, one_mul]

/-- **Equation (`eq:totalvariance:from:clt`)**: summed Hilbert-basis trace representation of total
asymptotic variance in the reversible setting. -/
theorem eq_totalvariance_from_clt {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π)
    (hrev : P.IsReversible π) (k : ℕ) :
    Summable (fun x : 𝒳 ↦ Complex.re ⟪normalizedBasisLp π x,
        (markovOp P π hπ ^ k * (2 • fundamentalOp P π hπ - 1) * markovOp P π hπ ^ k :
            Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π)
          ((π.real {x} : ℂ) • normalizedBasisLp π x)⟫_ℂ) ∧
      Summable (fun x : 𝒳 ↦ π.real {x} ^ 2) ∧
      ∑' x : 𝒳, asymptoticVarPt P π k x =
        (∑' x : 𝒳, Complex.re ⟪normalizedBasisLp π x,
          (markovOp P π hπ ^ k * (2 • fundamentalOp P π hπ - 1) * markovOp P π hπ ^ k :
              Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π)
            ((π.real {x} : ℂ) • normalizedBasisLp π x)⟫_ℂ) -
          ∑' x : 𝒳, π.real {x} ^ 2 := by
  have hsum_pi : Summable fun x : 𝒳 ↦ π.real {x} := by
    have hu : ∑' x : 𝒳, π {x} = π univ := by
      conv_rhs => rw [← Measure.sum_smul_dirac π]
      rw [Measure.sum_apply _ MeasurableSet.univ]; exact (tsum_congr fun _ ↦ by simp).symm
    simpa only [Measure.real] using
      ENNReal.summable_toReal (f := fun x : 𝒳 ↦ π {x}) (by rw [hu]; exact measure_ne_top π univ)
  have hpi_sq : Summable fun x : 𝒳 ↦ π.real {x} ^ 2 :=
    hsum_pi.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun x ↦ by
      rw [sq]; exact mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
  have htr_sum : Summable fun x : 𝒳 ↦ Complex.re ⟪normalizedBasisLp π x,
      (markovOp P π hπ ^ k * (2 • fundamentalOp P π hπ - 1) * markovOp P π hπ ^ k :
          Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π)
        ((π.real {x} : ℂ) • normalizedBasisLp π x)⟫_ℂ := by
    refine ((summable_asymptoticVarPt hP hπ k).add hpi_sq).congr fun x ↦ ?_
    rw [asymptoticVarPt_eq_re_inner_normalized hP hπ hrev k x, sub_add_cancel]
  refine ⟨htr_sum, hpi_sq, ?_⟩
  simp_rw [asymptoticVarPt_eq_re_inner_normalized hP hπ hrev k]
  exact htr_sum.tsum_sub hpi_sq

/-- Pointwise monotonicity `σ_{k+1}^2(x) ≤ σ_k^2(x)` for every state `x : 𝒳` when `P` is
reversible with respect to `π`. -/
theorem asymptoticVarPt_succ_le {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π)
    (hrev : P.IsReversible π) (k : ℕ) (x : 𝒳) :
    asymptoticVarPt P π (k + 1) x ≤ asymptoticVarPt P π k x := by
  set K := markovOp P π hπ
  set T := (2 • fundamentalOp P π hπ - 1 : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π)
  set w : Lp ℂ 2 π := (K ^ k) (basisVecLp π x)
  have hK := isSelfAdjoint_markovOp hπ hrev
  have hZK := commute_fundamentalOp_markovOp hπ
  have hcomm : Commute T K := by
    dsimp only [T]; rw [two_nsmul]; exact (hZK.add_left hZK).sub_left (Commute.one_left K)
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (two_nsmul_fundamentalOp_sub_one_mul_one_sub_markovOp_sq_nonneg hP hπ hrev)
  have hdiff_nn : 0 ≤ Complex.re ⟪w, (T * (1 - K ^ 2) : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π) w⟫_ℂ :=
    hpos.re_inner_nonneg_right w
  have hstep :
      ⟪w, T w⟫_ℂ - ⟪K w, T (K w)⟫_ℂ = ⟪w, (T * (1 - K ^ 2) : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π) w⟫_ℂ := by
    have hK_adj : ⟪K w, T (K w)⟫_ℂ = ⟪w, K (T (K w))⟫_ℂ := hK.isSymmetric w (T (K w))
    have hcomm_apply : K (T (K w)) = (T * K ^ 2) w := by
      change (K * T * K) w = (T * K ^ 2) w; rw [← hcomm.eq, mul_assoc, ← sq]
    rw [hK_adj, hcomm_apply, ← inner_sub_right, ← sub_apply T (T * K ^ 2) w]
    nth_rw 1 [← mul_one T]
    rw [← mul_sub]
  have hre_sub : Complex.re ⟪w, T w⟫_ℂ - Complex.re ⟪K w, T (K w)⟫_ℂ =
      Complex.re ⟪w, (T * (1 - K ^ 2) : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π) w⟫_ℂ := by
    rw [← Complex.sub_re, hstep]
  have hle : Complex.re ⟪K w, T (K w)⟫_ℂ ≤ Complex.re ⟪w, T w⟫_ℂ := by linarith
  rw [asymptoticVarPt_eq_re_inner hP hπ (k + 1) x, asymptoticVarPt_eq_re_inner hP hπ k x,
    pow_succ', mul_apply_eq_comp]
  exact sub_le_sub_right hle _

/-- **Theorem 2.1 (`thm:monotone-amse`), Part 2 (asymptotic variance form)**: if `P` is uniformly
ergodic and reversible with respect to `π`, then the total asymptotic variance is non-increasing in
the look-ahead step `k`: `∑' x, σ_{k+1}^2(x) ≤ ∑' x, σ_k^2(x)`. -/
theorem thm_2_1_reversible_amse {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π)
    (hrev : P.IsReversible π) :
    ∀ k : ℕ, ∑' x : 𝒳, asymptoticVarPt P π (k + 1) x ≤ ∑' x : 𝒳, asymptoticVarPt P π k x :=
  fun k ↦ (summable_asymptoticVarPt hP hπ (k + 1)).tsum_le_tsum
    (asymptoticVarPt_succ_le hP hπ hrev k) (summable_asymptoticVarPt hP hπ k)

/-- **Theorem 2.1 (`thm:monotone-amse`), Part 2 (asymptotic MSE form)**: under a stationary
Markovian observation scheme `IsMarkovScheme X π P Q`, uniform ergodicity, and reversibility,
`asymptoticMSE (lookAheadEst P X (k + 1)) π Q ≤ asymptoticMSE (lookAheadEst P X k) π Q`. -/
theorem asymptoticMSE_succ_le_of_isReversible {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) (hrev : P.IsReversible π)
    {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) (k : ℕ) :
    asymptoticMSE (fun n x ↦ lookAheadEst P X (k + 1) n x) π Q ≤
      asymptoticMSE (fun n x ↦ lookAheadEst P X k n x) π Q := by
  rw [asymptoticMSE_lookAheadEst_eq_of_isMarkovScheme hP hπ hX (k + 1),
    asymptoticMSE_lookAheadEst_eq_of_isMarkovScheme hP hπ hX k]
  exact ENNReal.ofReal_le_ofReal (thm_2_1_reversible_amse hP hπ hrev k)

end TraceAndTheorem2_1

end Papers.arxiv_2610_04069

end
