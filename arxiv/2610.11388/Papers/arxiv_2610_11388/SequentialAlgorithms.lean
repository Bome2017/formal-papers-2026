module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter Grünwald, "Sequential
Conditional Independence Testing with Machine Learning Models", arXiv:2610.11388 (v1),
https://arxiv.org/abs/2610.11388v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_11388/README.md. -/

public import PaperLib.Statistics.Sequential.EProcess
public import Papers.arxiv_2610_11388.ApproxEProcess
public import Papers.arxiv_2610_11388.Defs

import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Condexp

/-!
# Sequential Testing Algorithms, `(Y, Z)`-Measurability, and Derandomized Exponential E-Variables

This module formalizes the sequential machine-learning e-processes, the `(Y, Z)`-measurability
validity lemma, and the derandomized exponential e-variable with original `X` included for
Reyero-Lobo, Meziu, Arias, and Grünwald, *Sequential Conditional Independence Testing with Machine
Learning Models* (`arXiv:2610.11388v1`).

## Main declarations

- `pastYZFiltration`, `IsSeqModelXNullProcess`, `IsSeqModelXDummyNullProcess`: past-plus-`(Y, Z)`
  sub-σ-algebra and sequential model-X null and dummy-augmented process hypotheses.
- `seqExpStep`, `seqExpProcess`, `condExp_seqExpStep_eq_one`, `isTestMartingale_seqExpProcess`,
  `isEProcess_seqExpProcess`: Algorithm 1 sequential exponential test martingale and e-process with
  `(ℱ_{n-1} ⊔ σ(Y_n, Z_n))`-measurable tuning parameter `etahat n`.
- `seqCBRBStep`, `seqCBRBProcess`, `seqCBCapLossStep`, `seqCBCapLossProcess`, `seqCBStep`,
  `seqCBProcess`, `seqCBClipStep`, `seqCBClipProcess`: sequential coin-betting and unbounded-loss
  test martingales and e-processes (`isEProcess_seqCBRBProcess`, `isEProcess_seqCBCapLossProcess`,
  `isEProcess_seqCBProcess`, `isEProcess_seqCBClipProcess`).
- `derandExpEVal`, `integral_derandExpEVal_eq_one`, `isEVariableFor_derandExpEVal`: finite-sample
  derandomized exponential e-variable including the original `X` in the normalizing average.

## Source correspondence

- Remark 3.1, Algorithm 1, and Appendix E.1:
  `IsSeqModelXNullProcess`, `seqExpStep`, `seqExpProcess`, `condExp_seqExpStep_eq_one`,
  `isTestMartingale_seqExpProcess`, `isEProcess_seqExpProcess`.
- Appendix A.2: `seqCBRBProcess`,
  `seqCBCapLossProcess`, `seqCBProcess`, `seqCBClipProcess` and their `IsTestMartingale` /
  `IsEProcess` theorems.
- Appendix A.3 (`\label{app:algo}`, paragraph *Derandomization in practice*): `derandExpEVal`,
  `integral_derandExpEVal_eq_one`, `isEVariableFor_derandExpEVal`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2610_11388

/-! ### 1. Sequential model-X null processes and `(Y, Z)`-measurability -/

section SequentialNullProcesses

variable {Ω 𝓧 𝓨 𝓨' 𝓩 : Type*} {mΩ : MeasurableSpace Ω}

/-- Past-plus-current-`(Y, Z)` sub-σ-algebra `𝒢_n = ℱ_{n - 1} ⊔ σ(Y_n, Z_n)`. -/
@[expose, instance_reducible]
def pastYZFiltration [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    (ℱ : Filtration ℕ mΩ) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩)
    (n : ℕ) : MeasurableSpace Ω :=
  ℱ (n - 1) ⊔ MeasurableSpace.comap (fun ω ↦ (Y n ω, Z n ω)) inferInstance

/-- Definitional expansion of `pastYZFiltration`. -/
lemma pastYZFiltration_def [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    (ℱ : Filtration ℕ mΩ) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) (n : ℕ) :
    pastYZFiltration ℱ Y Z n =
      ℱ (n - 1) ⊔ MeasurableSpace.comap (fun ω ↦ (Y n ω, Z n ω)) inferInstance :=
  rfl

/-- `pastYZFiltration ℱ Y Z n` is bounded above by `ℱ n` when `(Y n, Z n)` is `ℱ n`-measurable. -/
lemma pastYZFiltration_le [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    (ℱ : Filtration ℕ mΩ) {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩} {n : ℕ}
    (hYZ : Measurable[ℱ n] (fun ω ↦ (Y n ω, Z n ω))) :
    pastYZFiltration ℱ Y Z n ≤ ℱ n :=
  sup_le (ℱ.mono (Nat.sub_le n 1)) hYZ.comap_le

/-- `pastYZFiltration ℱ Y Z n` is a sub-σ-algebra of `mΩ` when `(Y n, Z n)` is `ℱ n`-measurable. -/
lemma pastYZFiltration_le_ambient [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    (ℱ : Filtration ℕ mΩ) {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {n : ℕ} (hYZ : Measurable[ℱ n] (fun ω ↦ (Y n ω, Z n ω))) :
    pastYZFiltration ℱ Y Z n ≤ mΩ :=
  (pastYZFiltration_le ℱ hYZ).trans (ℱ.le n)

/-- `ℱ (n - 1)` is a sub-σ-algebra of `pastYZFiltration ℱ Y Z n`. -/
lemma filtration_pred_le_pastYZFiltration [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    (ℱ : Filtration ℕ mΩ) (Y : ℕ → Ω → 𝓨)
    (Z : ℕ → Ω → 𝓩) (n : ℕ) : ℱ (n - 1) ≤ pastYZFiltration ℱ Y Z n :=
  le_sup_left

/-- Sequential model-X conditional independence null process: `X n` and `(Y n, Z n)` are
`ℱ n`-measurable for every `n ≥ 1`, and conditionally on `pastYZFiltration ℱ Y Z n`, the law of
`X n` is `K (Z n ω)` `P`-almost surely. -/
@[expose] def IsSeqModelXNullProcess [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsFiniteMeasure P] (K : Kernel 𝓩 𝓧) : Prop :=
  ∀ n ≥ 1, Measurable[ℱ n] (X n) ∧ Measurable[ℱ n] (fun ω ↦ (Y n ω, Z n ω)) ∧
    ∀ᵐ ω ∂P,
      (condExpKernel P (pastYZFiltration ℱ Y Z n) ω).map (X n) = K (Z n ω)

/-- Definitional expansion of `IsSeqModelXNullProcess`. -/
lemma isSeqModelXNullProcess_def [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsFiniteMeasure P] (K : Kernel 𝓩 𝓧) :
    IsSeqModelXNullProcess X Y Z ℱ P K =
      (∀ n ≥ 1, Measurable[ℱ n] (X n) ∧ Measurable[ℱ n] (fun ω ↦ (Y n ω, Z n ω)) ∧
        ∀ᵐ ω ∂P,
          (condExpKernel P (pastYZFiltration ℱ Y Z n) ω).map (X n) = K (Z n ω)) :=
  rfl

/-- Characterization of `IsSeqModelXNullProcess`. -/
@[simp, grind =]
lemma isSeqModelXNullProcess_iff [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P] {K : Kernel 𝓩 𝓧} :
    IsSeqModelXNullProcess X Y Z ℱ P K ↔
      ∀ n ≥ 1, Measurable[ℱ n] (X n) ∧ Measurable[ℱ n] (fun ω ↦ (Y n ω, Z n ω)) ∧
        ∀ᵐ ω ∂P,
          (condExpKernel P (pastYZFiltration ℱ Y Z n) ω).map (X n) = K (Z n ω) :=
  Iff.rfl

/-- Sequential dummy-augmented model-X null process: `Xtilde n`, `X n`, and `(Y n, Z n)` are
`ℱ n`-measurable for every `n ≥ 1`, and conditionally on `pastYZFiltration ℱ Y Z n`, the pair
`(Xtilde n, X n)` is swap-invariant `P`-almost surely. -/
@[expose] def IsSeqModelXDummyNullProcess [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    (Xtilde X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsFiniteMeasure P] : Prop :=
  ∀ n ≥ 1, Measurable[ℱ n] (Xtilde n) ∧ Measurable[ℱ n] (X n) ∧
    Measurable[ℱ n] (fun ω ↦ (Y n ω, Z n ω)) ∧
    ∀ᵐ ω ∂P,
      ((condExpKernel P (pastYZFiltration ℱ Y Z n) ω).map
        (fun ω' ↦ (Xtilde n ω', X n ω'))).map Prod.swap =
      (condExpKernel P (pastYZFiltration ℱ Y Z n) ω).map (fun ω' ↦ (Xtilde n ω', X n ω'))

/-- Definitional expansion of `IsSeqModelXDummyNullProcess`. -/
lemma isSeqModelXDummyNullProcess_def [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    (Xtilde X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) [IsFiniteMeasure P] :
    IsSeqModelXDummyNullProcess Xtilde X Y Z ℱ P =
      (∀ n ≥ 1, Measurable[ℱ n] (Xtilde n) ∧ Measurable[ℱ n] (X n) ∧
        Measurable[ℱ n] (fun ω ↦ (Y n ω, Z n ω)) ∧
        ∀ᵐ ω ∂P,
          ((condExpKernel P (pastYZFiltration ℱ Y Z n) ω).map
            (fun ω' ↦ (Xtilde n ω', X n ω'))).map Prod.swap =
          (condExpKernel P (pastYZFiltration ℱ Y Z n) ω).map
            (fun ω' ↦ (Xtilde n ω', X n ω'))) :=
  rfl

/-- Characterization of `IsSeqModelXDummyNullProcess`. -/
@[simp, grind =]
lemma isSeqModelXDummyNullProcess_iff [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {Xtilde X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsFiniteMeasure P] :
    IsSeqModelXDummyNullProcess Xtilde X Y Z ℱ P ↔
      ∀ n ≥ 1, Measurable[ℱ n] (Xtilde n) ∧ Measurable[ℱ n] (X n) ∧
        Measurable[ℱ n] (fun ω ↦ (Y n ω, Z n ω)) ∧
        ∀ᵐ ω ∂P,
          ((condExpKernel P (pastYZFiltration ℱ Y Z n) ω).map
            (fun ω' ↦ (Xtilde n ω', X n ω'))).map Prod.swap =
          (condExpKernel P (pastYZFiltration ℱ Y Z n) ω).map
            (fun ω' ↦ (Xtilde n ω', X n ω')) :=
  Iff.rfl

private lemma condExp_uncurry_ae_eq_integral_map_seq {Ω' 𝓣 : Type*} {m mΩ' : MeasurableSpace Ω'}
    [StandardBorelSpace Ω'] [m𝓣 : MeasurableSpace 𝓣]
    {P : Measure Ω'} [IsProbabilityMeasure P] (hm : m ≤ mΩ')
    {T : Ω' → 𝓣} (hT : Measurable T) {F : Ω' → 𝓣 → ℝ}
    (hF : @StronglyMeasurable (Ω' × 𝓣) ℝ _ (m.prod m𝓣) (Function.uncurry F))
    (hint : Integrable (fun ω ↦ F ω (T ω)) P) :
    P[fun ω ↦ F ω (T ω) | m] =ᵐ[P]
      fun ω ↦ ∫ t, F ω t ∂((condExpKernel P m ω).map T) := by
  let mP : MeasurableSpace (Ω' × Ω') := m.prod mΩ'
  let G : Ω' × Ω' → ℝ := fun p ↦ F p.1 (T p.2)
  have hdiag : @Measurable Ω' (Ω' × Ω') mΩ' mP Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  have hmap_pair : @Measurable (Ω' × Ω') (Ω' × 𝓣) mP (m.prod m𝓣) (Prod.map id T) :=
    @Measurable.prodMap Ω' Ω' Ω' 𝓣 m m mΩ' m𝓣 id T (@measurable_id Ω' m) hT
  have hG_sm : @StronglyMeasurable (Ω' × Ω') ℝ _ mP G := hF.comp_measurable hmap_pair
  have hG_int_map : @Integrable ℝ _ _ (Ω' × Ω') mP G
      (@Measure.map Ω' (Ω' × Ω') mΩ' mP Function.diag P) :=
    (@integrable_map_measure Ω' ℝ mΩ' P _ _ (Ω' × Ω') mP Function.diag G
      hG_sm.aestronglyMeasurable hdiag.aemeasurable).mpr hint
  have hG_int : @Integrable ℝ _ _ (Ω' × Ω') mP G ((P.trim hm) ⊗ₘ condExpKernel P m) := by
    rwa [compProd_trim_condExpKernel hm]
  let g : Ω' → ℝ := fun ω ↦ ∫ ω', G (ω, ω') ∂(condExpKernel P m ω)
  have hg_sm : StronglyMeasurable[m] g :=
    @StronglyMeasurable.integral_kernel_prod_right Ω' Ω' m mΩ' (condExpKernel P m) ℝ _ _ _
      (fun ω ω' ↦ G (ω, ω')) hG_sm
  have hg_int_trim : @Integrable ℝ _ _ Ω' m g (P.trim hm) := by
    simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply] using
      (@Integrable.integral_compProd Unit Ω' Ω' ℝ _ m mΩ' _ () (Kernel.const Unit (P.trim hm)) _
        (Kernel.prodMkLeft Unit (condExpKernel P m)) _ _ G hG_int)
  have hg_int : Integrable g P :=
    memLp_one_iff_integrable.mp
      (memLp_of_memLp_trim hm (memLp_one_iff_integrable.mpr hg_int_trim))
  have hce_eq : g =ᵐ[P] P[fun ω ↦ F ω (T ω) | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hint
      (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable
    rw [setIntegral_trim hm hg_sm hs]
    have h1 := (@Measure.setIntegral_compProd Ω' Ω' m mΩ' (condExpKernel P m) (P.trim hm) _ _ ℝ
      _ _ s hs Set.univ MeasurableSet.univ G hG_int.integrableOn).symm
    simp only [setIntegral_univ] at h1
    change ∫ ω in s, g ω ∂(P.trim hm) =
      ∫ p in s ×ˢ Set.univ, G p ∂((P.trim hm) ⊗ₘ condExpKernel P m) at h1
    rw [h1, compProd_trim_condExpKernel hm,
      @setIntegral_map Ω' ℝ mΩ' _ _ P (Ω' × Ω') mP Function.diag G (s ×ˢ Set.univ)
        (hs.prod MeasurableSet.univ) hG_sm.aestronglyMeasurable hdiag.aemeasurable]
    have hpre : Function.diag ⁻¹' (s ×ˢ Set.univ) = s := by ext ω; simp
    rw [hpre]; rfl
  refine hce_eq.symm.trans (Eventually.of_forall fun ω ↦ ?_)
  have hslice : StronglyMeasurable (F ω) := @StronglyMeasurable.of_uncurry_left Ω' ℝ 𝓣 _ m m𝓣 F hF ω
  exact (integral_map hT.aemeasurable hslice.aestronglyMeasurable).symm

private lemma testMartingale_cumProdProcess_of_condExp_one
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {step : ℕ → Ω → ℝ} (hadp : StronglyAdapted ℱ step)
    (hnn : ∀ n ≥ 1, 0 ≤ᵐ[P] step n)
    (hcond : ∀ n ≥ 1, P[step n | ℱ (n - 1)] =ᵐ[P] 1)
    (hint_step : ∀ n ≥ 1, Integrable (step n) P)
    (hint_prod : ∀ n ≥ 1, Integrable (cumProdProcess step (n - 1) * step n) P) :
    IsTestMartingale (cumProdProcess step) ℱ P := by
  have hadp_cum := stronglyAdapted_cumProdProcess hadp
  have hnn_cum : ∀ n, 0 ≤ᵐ[P] cumProdProcess step n := fun n ↦ by
    induction n with
    | zero => exact Eventually.of_forall fun _ ↦ zero_le_one
    | succ k ih =>
      filter_upwards [ih, hnn (k + 1) (Nat.succ_pos _)] with ω h1 h2
      rw [cumProdProcess_succ]
      exact mul_nonneg h1 h2
  have hint_cum : ∀ n, Integrable (cumProdProcess step n) P := fun n ↦ by
    cases n with
    | zero =>
      have h0 : cumProdProcess step 0 = fun _ ↦ 1 := funext (cumProdProcess_zero step)
      rw [h0]; exact integrable_const 1
    | succ k =>
      have heq : cumProdProcess step (k + 1) = cumProdProcess step k * step (k + 1) := by
        ext ω; rw [cumProdProcess_succ, Pi.mul_apply]
      rw [heq]
      exact hint_prod (k + 1) (Nat.succ_pos _)
  have hmart : Martingale (cumProdProcess step) ℱ P := by
    refine martingale_nat hadp_cum hint_cum fun i ↦ ?_
    have heq : cumProdProcess step (i + 1) = cumProdProcess step i * step (i + 1) := by
      ext ω; rw [cumProdProcess_succ, Pi.mul_apply]
    have hpull : P[cumProdProcess step (i + 1) | ℱ i] =ᵐ[P]
        cumProdProcess step i * P[step (i + 1) | ℱ i] := by
      rw [heq]
      exact condExp_mul_of_stronglyMeasurable_left (hadp_cum i)
        (hint_prod (i + 1) (Nat.succ_pos _)) (hint_step (i + 1) (Nat.succ_pos _))
    filter_upwards [hpull, hcond (i + 1) (Nat.succ_pos _)] with ω h1 h2
    simp only [Nat.add_sub_cancel, Pi.one_apply] at h2
    rw [h1, Pi.mul_apply, h2, mul_one]
  refine ⟨hmart, hnn_cum, ?_⟩
  simp [cumProdProcess_zero]

private lemma condExp_eq_one_of_pastYZ_condExp_eq_one
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩} {n : ℕ} {step : Ω → ℝ}
    (hYZ : Measurable[ℱ n] (fun ω ↦ (Y n ω, Z n ω)))
    (hcond_yz : P[step | pastYZFiltration ℱ Y Z n] =ᵐ[P] 1) :
    P[step | ℱ (n - 1)] =ᵐ[P] 1 := by
  have hm12 := filtration_pred_le_pastYZFiltration ℱ Y Z n
  have hm2 := pastYZFiltration_le_ambient ℱ hYZ
  have htower := condExp_condExp_of_le (μ := P) hm12 hm2 (f := step)
  have h1 : P[P[step | pastYZFiltration ℱ Y Z n] | ℱ (n - 1)] =ᵐ[P]
      P[(1 : Ω → ℝ) | ℱ (n - 1)] := condExp_congr_ae hcond_yz
  have hconst := condExp_const (μ := P) (ℱ.le (n - 1)) (1 : ℝ)
  exact htower.symm.trans (h1.trans (Eventually.of_forall fun ω ↦ congrFun hconst ω))

/-- **One-step sequential exponential e-variable** (`E_{\mathrm{exp}, n}` in Algorithm 1) at
step `n` (`0 ↦ 1`, `n ≥ 1 ↦ expEVal K (mhat n ω) l (etahat n ω) (X n ω, Y n ω, Z n ω)`). -/
@[expose] noncomputable def seqExpStep [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (etahat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun ω ↦ expEVal K (mhat (n + 1) ω) l (etahat (n + 1) ω)
      (X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω)

/-- Definitional expansion of `seqExpStep`. -/
lemma seqExpStep_def [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (etahat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) :
    seqExpStep K mhat l etahat X Y Z = Nat.rec (fun _ ↦ 1) (fun n _ ω ↦
      expEVal K (mhat (n + 1) ω) l (etahat (n + 1) ω)
        (X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω)) := by
  ext n ω; cases n <;> rfl

/-- Evaluation of `seqExpStep` at `0`. -/
@[simp, grind =]
lemma seqExpStep_zero [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (etahat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) (ω : Ω) :
    seqExpStep K mhat l etahat X Y Z 0 ω = 1 := rfl

/-- Evaluation of `seqExpStep` at `n + 1`. -/
@[simp, grind =]
lemma seqExpStep_succ [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (etahat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) (n : ℕ) (ω : Ω) :
    seqExpStep K mhat l etahat X Y Z (n + 1) ω =
      expEVal K (mhat (n + 1) ω) l (etahat (n + 1) ω)
        (X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω) := rfl

/-- **Algorithm 1 sequential exponential e-process** (`∏_{i=1}^n E_{\mathrm{exp}, i}`). -/
@[expose] noncomputable def seqExpProcess [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨')
    (l : 𝓨' × 𝓨 → ℝ) (etahat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨)
    (Z : ℕ → Ω → 𝓩) : ℕ → Ω → ℝ :=
  cumProdProcess (seqExpStep K mhat l etahat X Y Z)

/-- Definitional expansion of `seqExpProcess`. -/
lemma seqExpProcess_def [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (etahat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) :
    seqExpProcess K mhat l etahat X Y Z =
      cumProdProcess (seqExpStep K mhat l etahat X Y Z) := rfl

/-- Evaluation of `seqExpProcess` at `0`. -/
@[simp, grind =]
lemma seqExpProcess_zero [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (etahat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) (ω : Ω) :
    seqExpProcess K mhat l etahat X Y Z 0 ω = 1 := rfl

/-- One-step recursion for `seqExpProcess`. -/
@[simp, grind =]
lemma seqExpProcess_succ [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (etahat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) (n : ℕ) (ω : Ω) :
    seqExpProcess K mhat l etahat X Y Z (n + 1) ω =
      seqExpProcess K mhat l etahat X Y Z n ω *
        expEVal K (mhat (n + 1) ω) l (etahat (n + 1) ω)
          (X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω) := rfl

private lemma step_condExp_eq_one_of_seqModelXNull [StandardBorelSpace Ω]
    [m𝓧 : MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {K : Kernel 𝓩 𝓧}
    (hnull : IsSeqModelXNullProcess X Y Z ℱ P K)
    {n : ℕ} (hn : 1 ≤ n)
    (F : Ω → 𝓧 → ℝ)
    (hF : @StronglyMeasurable (Ω × 𝓧) ℝ _ ((pastYZFiltration ℱ Y Z n).prod m𝓧)
      (Function.uncurry F))
    (hint : Integrable (fun ω ↦ F ω (X n ω)) P)
    (hK_one : ∀ᵐ ω ∂P, ∫ x', F ω x' ∂K (Z n ω) = 1) :
    P[fun ω ↦ F ω (X n ω) | ℱ (n - 1)] =ᵐ[P] 1 := by
  obtain ⟨hXn, hYZn, hker⟩ := hnull n hn
  have hm_yz := pastYZFiltration_le_ambient ℱ hYZn
  have hXn_amb : Measurable (X n) := hXn.mono (ℱ.le n) le_rfl
  have hce_yz := condExp_uncurry_ae_eq_integral_map_seq hm_yz hXn_amb hF hint
  have hcond_yz : P[fun ω ↦ F ω (X n ω) | pastYZFiltration ℱ Y Z n] =ᵐ[P] 1 := by
    filter_upwards [hce_yz, hker, hK_one] with ω h1 h2 h3
    rw [h1, h2, h3]; rfl
  exact condExp_eq_one_of_pastYZ_condExp_eq_one hYZn hcond_yz

/-- **Lemma — `(Y, Z)`-measurability of `seqExpStep`**: under
`IsSeqModelXNullProcess X Y Z ℱ P K`, if for each `n ≥ 1`, `(ω, x) ↦ expEVal K (mhat n ω) l
(etahat n ω) (x, Y n ω, Z n ω)` is `(pastYZFiltration ℱ Y Z n × 𝓧)`-strongly measurable,
the tilted loss `x' ↦ exp (-etahat n ω * l (mhat n ω (x', Z n ω), Y n ω))` is `K (Z n ω)`-
integrable, and the step is `P`-integrable, then `P[seqExpStep ... n | ℱ (n - 1)] =ᵐ[P] 1`. -/
theorem condExp_seqExpStep_eq_one [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {etahat : ℕ → Ω → ℝ}
    {X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnull : IsSeqModelXNullProcess X Y Z ℱ P K)
    {n : ℕ} (hn : 1 ≤ n)
    (hF : @StronglyMeasurable (Ω × 𝓧) ℝ _ ((pastYZFiltration ℱ Y Z n).prod inferInstance)
      (Function.uncurry fun ω x' ↦ expEVal K (mhat n ω) l (etahat n ω) (x', Y n ω, Z n ω)))
    (hint_step : Integrable (seqExpStep K mhat l etahat X Y Z n) P)
    (hint_K : ∀ ω, Integrable (fun x' ↦
      Real.exp (-etahat n ω * l (mhat n ω (x', Z n ω), Y n ω))) (K (Z n ω))) :
    P[seqExpStep K mhat l etahat X Y Z n | ℱ (n - 1)] =ᵐ[P] 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine step_condExp_eq_one_of_seqModelXNull hnull hn _ hF hint_step ?_
  refine Eventually.of_forall fun ω ↦ ?_
  simp only [expEVal_def, integral_div]
  have hint_pos : 0 < ∫ x', Real.exp
      (-etahat (k + 1) ω * l (mhat (k + 1) ω (x', Z (k + 1) ω), Y (k + 1) ω))
      ∂K (Z (k + 1) ω) := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) (hint_K ω)]
    have hsupp : Function.support (fun x' ↦
        Real.exp (-etahat (k + 1) ω * l (mhat (k + 1) ω (x', Z (k + 1) ω), Y (k + 1) ω))) =
        univ := by ext x'; simp [(Real.exp_pos _).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  exact div_self hint_pos.ne'

/-- **Algorithm 1 test martingale guarantee**: under
`IsSeqModelXNullProcess`, for `(ℱ (n - 1) ⊔ σ(Y n, Z n))`-measurable `mhat n, etahat n` with
`seqExpStep` `ℱ`-adapted, integrable, and forming integrable cumulative products, `seqExpProcess` is
an `IsTestMartingale` under `P`. -/
theorem isTestMartingale_seqExpProcess [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {etahat : ℕ → Ω → ℝ}
    {X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnull : IsSeqModelXNullProcess X Y Z ℱ P K)
    (hadp : StronglyAdapted ℱ (seqExpStep K mhat l etahat X Y Z))
    (hF : ∀ n ≥ 1,
      @StronglyMeasurable (Ω × 𝓧) ℝ _ ((pastYZFiltration ℱ Y Z n).prod inferInstance)
        (Function.uncurry fun ω x' ↦ expEVal K (mhat n ω) l (etahat n ω) (x', Y n ω, Z n ω)))
    (hint_step : ∀ n ≥ 1, Integrable (seqExpStep K mhat l etahat X Y Z n) P)
    (hint_prod : ∀ n ≥ 1, Integrable
      (seqExpProcess K mhat l etahat X Y Z (n - 1) * seqExpStep K mhat l etahat X Y Z n) P)
    (hint_K : ∀ n ≥ 1, ∀ ω, Integrable (fun x' ↦
      Real.exp (-etahat n ω * l (mhat n ω (x', Z n ω), Y n ω))) (K (Z n ω))) :
    IsTestMartingale (seqExpProcess K mhat l etahat X Y Z) ℱ P := by
  refine testMartingale_cumProdProcess_of_condExp_one hadp (fun n hn ↦ ?_)
    (fun n hn ↦ condExp_seqExpStep_eq_one hnull hn (hF n hn) (hint_step n hn) (hint_K n hn))
    hint_step hint_prod
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Eventually.of_forall fun ω ↦ (expEVal_pos (hint_K (k + 1) hn ω)).le

/-- **Algorithm 1 e-process guarantee** on any σ-finite filtration
`[SigmaFiniteFiltration P ℱ]` (providing optional stopping and Ville calibration). -/
theorem isEProcess_seqExpProcess [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {etahat : ℕ → Ω → ℝ}
    {X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [SigmaFiniteFiltration P ℱ]
    (hnull : IsSeqModelXNullProcess X Y Z ℱ P K)
    (hadp : StronglyAdapted ℱ (seqExpStep K mhat l etahat X Y Z))
    (hF : ∀ n ≥ 1,
      @StronglyMeasurable (Ω × 𝓧) ℝ _ ((pastYZFiltration ℱ Y Z n).prod inferInstance)
        (Function.uncurry fun ω x' ↦ expEVal K (mhat n ω) l (etahat n ω) (x', Y n ω, Z n ω)))
    (hint_step : ∀ n ≥ 1, Integrable (seqExpStep K mhat l etahat X Y Z n) P)
    (hint_prod : ∀ n ≥ 1, Integrable
      (seqExpProcess K mhat l etahat X Y Z (n - 1) * seqExpStep K mhat l etahat X Y Z n) P)
    (hint_K : ∀ n ≥ 1, ∀ ω, Integrable (fun x' ↦
      Real.exp (-etahat n ω * l (mhat n ω (x', Z n ω), Y n ω))) (K (Z n ω))) :
    IsEProcess (seqExpProcess K mhat l etahat X Y Z) ℱ P :=
  (isTestMartingale_seqExpProcess hnull hadp hF hint_step hint_prod hint_K).isEProcess

end SequentialNullProcesses

/-! ### 2. Sequential coin-betting and unbounded-loss processes -/

section SequentialCoinBetting

variable {Ω 𝓧 𝓨 𝓨' 𝓩 : Type*} {mΩ : MeasurableSpace Ω}

/-- **One-step derandomized coin-betting e-variable** (`E_{\mathrm{cb}, n}`). -/
@[expose] noncomputable def seqCBRBStep [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lamhat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun ω ↦ cbRBEVal K (mhat (n + 1) ω) l (lamhat (n + 1) ω)
      (X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω)

/-- Definitional expansion of `seqCBRBStep`. -/
lemma seqCBRBStep_def [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lamhat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) :
    seqCBRBStep K mhat l lamhat X Y Z = Nat.rec (fun _ ↦ 1) (fun n _ ω ↦
      cbRBEVal K (mhat (n + 1) ω) l (lamhat (n + 1) ω)
        (X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω)) := by
  ext n ω; cases n <;> rfl

/-- Evaluation of `seqCBRBStep` at `0`. -/
@[simp, grind =]
lemma seqCBRBStep_zero [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lamhat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) (ω : Ω) :
    seqCBRBStep K mhat l lamhat X Y Z 0 ω = 1 := rfl

/-- Evaluation of `seqCBRBStep` at `n + 1`. -/
@[simp, grind =]
lemma seqCBRBStep_succ [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lamhat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) (n : ℕ) (ω : Ω) :
    seqCBRBStep K mhat l lamhat X Y Z (n + 1) ω =
      cbRBEVal K (mhat (n + 1) ω) l (lamhat (n + 1) ω)
        (X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω) := rfl

/-- **Sequential derandomized coin-betting e-process**. -/
@[expose] noncomputable def seqCBRBProcess [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨')
    (l : 𝓨' × 𝓨 → ℝ) (lamhat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨)
    (Z : ℕ → Ω → 𝓩) : ℕ → Ω → ℝ :=
  cumProdProcess (seqCBRBStep K mhat l lamhat X Y Z)

/-- Definitional expansion of `seqCBRBProcess`. -/
lemma seqCBRBProcess_def [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lamhat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) :
    seqCBRBProcess K mhat l lamhat X Y Z =
      cumProdProcess (seqCBRBStep K mhat l lamhat X Y Z) := rfl

/-- **One-step loss-capped coin-betting e-variable** (`E_{\mathrm{cb}}^{\lambda, M}`). -/
@[expose] noncomputable def seqCBCapLossStep [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨')
    (l : 𝓨' × 𝓨 → ℝ) (lamhat Mhat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨)
    (Z : ℕ → Ω → 𝓩) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun ω ↦ cbCapLossEVal K (mhat (n + 1) ω) l (lamhat (n + 1) ω) (Mhat (n + 1) ω)
      (X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω)

/-- Definitional expansion of `seqCBCapLossStep`. -/
lemma seqCBCapLossStep_def [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lamhat Mhat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) :
    seqCBCapLossStep K mhat l lamhat Mhat X Y Z = Nat.rec (fun _ ↦ 1) (fun n _ ω ↦
      cbCapLossEVal K (mhat (n + 1) ω) l (lamhat (n + 1) ω) (Mhat (n + 1) ω)
        (X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω)) := by
  ext n ω; cases n <;> rfl

/-- Evaluation of `seqCBCapLossStep` at `0`. -/
@[simp, grind =]
lemma seqCBCapLossStep_zero [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lamhat Mhat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) (ω : Ω) :
    seqCBCapLossStep K mhat l lamhat Mhat X Y Z 0 ω = 1 := rfl

/-- Evaluation of `seqCBCapLossStep` at `n + 1`. -/
@[simp, grind =]
lemma seqCBCapLossStep_succ [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lamhat Mhat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩)
    (n : ℕ) (ω : Ω) :
    seqCBCapLossStep K mhat l lamhat Mhat X Y Z (n + 1) ω =
      cbCapLossEVal K (mhat (n + 1) ω) l (lamhat (n + 1) ω) (Mhat (n + 1) ω)
        (X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω) := rfl

/-- **Sequential loss-capped coin-betting e-process** for unbounded losses. -/
@[expose] noncomputable def seqCBCapLossProcess [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨')
    (l : 𝓨' × 𝓨 → ℝ) (lamhat Mhat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨)
    (Z : ℕ → Ω → 𝓩) : ℕ → Ω → ℝ :=
  cumProdProcess (seqCBCapLossStep K mhat l lamhat Mhat X Y Z)

/-- Definitional expansion of `seqCBCapLossProcess`. -/
lemma seqCBCapLossProcess_def [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    (K : Kernel 𝓩 𝓧) (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lamhat Mhat : ℕ → Ω → ℝ) (X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) :
    seqCBCapLossProcess K mhat l lamhat Mhat X Y Z =
      cumProdProcess (seqCBCapLossStep K mhat l lamhat Mhat X Y Z) := rfl

/-- **One-step randomized coin-betting e-variable** (`cbEVal`) with dummy draw `Xtilde n`. -/
@[expose] def seqCBStep (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (lamhat : ℕ → Ω → ℝ)
    (Xtilde X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun ω ↦ cbEVal (mhat (n + 1) ω) l (lamhat (n + 1) ω)
      (Xtilde (n + 1) ω, X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω)

/-- Definitional expansion of `seqCBStep`. -/
lemma seqCBStep_def (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (lamhat : ℕ → Ω → ℝ)
    (Xtilde X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) :
    seqCBStep mhat l lamhat Xtilde X Y Z = Nat.rec (fun _ ↦ 1) (fun n _ ω ↦
      cbEVal (mhat (n + 1) ω) l (lamhat (n + 1) ω)
        (Xtilde (n + 1) ω, X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω)) := by
  ext n ω; cases n <;> rfl

/-- Evaluation of `seqCBStep` at `0`. -/
@[simp, grind =]
lemma seqCBStep_zero (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (lamhat : ℕ → Ω → ℝ)
    (Xtilde X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) (ω : Ω) :
    seqCBStep mhat l lamhat Xtilde X Y Z 0 ω = 1 := rfl

/-- Evaluation of `seqCBStep` at `n + 1`. -/
@[simp, grind =]
lemma seqCBStep_succ (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (lamhat : ℕ → Ω → ℝ)
    (Xtilde X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) (n : ℕ) (ω : Ω) :
    seqCBStep mhat l lamhat Xtilde X Y Z (n + 1) ω =
      cbEVal (mhat (n + 1) ω) l (lamhat (n + 1) ω)
        (Xtilde (n + 1) ω, X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω) := rfl

/-- **Sequential randomized coin-betting e-process** (`cumProdProcess` of `seqCBStep`). -/
@[expose] def seqCBProcess (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (lamhat : ℕ → Ω → ℝ)
    (Xtilde X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) : ℕ → Ω → ℝ :=
  cumProdProcess (seqCBStep mhat l lamhat Xtilde X Y Z)

/-- Definitional expansion of `seqCBProcess`. -/
lemma seqCBProcess_def (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (lamhat : ℕ → Ω → ℝ)
    (Xtilde X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) :
    seqCBProcess mhat l lamhat Xtilde X Y Z =
      cumProdProcess (seqCBStep mhat l lamhat Xtilde X Y Z) := rfl

/-- **One-step difference-clipped coin-betting e-variable**. -/
@[expose] noncomputable def seqCBClipStep (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lamhat Mhat : ℕ → Ω → ℝ) (Xtilde X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) :
    ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun ω ↦ cbClipEVal (mhat (n + 1) ω) l (lamhat (n + 1) ω) (Mhat (n + 1) ω)
      (Xtilde (n + 1) ω, X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω)

/-- Definitional expansion of `seqCBClipStep`. -/
lemma seqCBClipStep_def (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lamhat Mhat : ℕ → Ω → ℝ) (Xtilde X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) :
    seqCBClipStep mhat l lamhat Mhat Xtilde X Y Z = Nat.rec (fun _ ↦ 1) (fun n _ ω ↦
      cbClipEVal (mhat (n + 1) ω) l (lamhat (n + 1) ω) (Mhat (n + 1) ω)
        (Xtilde (n + 1) ω, X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω)) := by
  ext n ω; cases n <;> rfl

/-- Evaluation of `seqCBClipStep` at `0`. -/
@[simp, grind =]
lemma seqCBClipStep_zero (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lamhat Mhat : ℕ → Ω → ℝ) (Xtilde X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩)
    (ω : Ω) : seqCBClipStep mhat l lamhat Mhat Xtilde X Y Z 0 ω = 1 := rfl

/-- Evaluation of `seqCBClipStep` at `n + 1`. -/
@[simp, grind =]
lemma seqCBClipStep_succ (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lamhat Mhat : ℕ → Ω → ℝ) (Xtilde X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩)
    (n : ℕ) (ω : Ω) :
    seqCBClipStep mhat l lamhat Mhat Xtilde X Y Z (n + 1) ω =
      cbClipEVal (mhat (n + 1) ω) l (lamhat (n + 1) ω) (Mhat (n + 1) ω)
        (Xtilde (n + 1) ω, X (n + 1) ω, Y (n + 1) ω, Z (n + 1) ω) := rfl

/-- **Sequential difference-clipped coin-betting e-process**. -/
@[expose] noncomputable def seqCBClipProcess (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lamhat Mhat : ℕ → Ω → ℝ) (Xtilde X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) :
    ℕ → Ω → ℝ :=
  cumProdProcess (seqCBClipStep mhat l lamhat Mhat Xtilde X Y Z)

/-- Definitional expansion of `seqCBClipProcess`. -/
lemma seqCBClipProcess_def (mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lamhat Mhat : ℕ → Ω → ℝ) (Xtilde X : ℕ → Ω → 𝓧) (Y : ℕ → Ω → 𝓨) (Z : ℕ → Ω → 𝓩) :
    seqCBClipProcess mhat l lamhat Mhat Xtilde X Y Z =
      cumProdProcess (seqCBClipStep mhat l lamhat Mhat Xtilde X Y Z) := rfl

private lemma step_condExp_eq_one_of_seqModelXDummyNull [StandardBorelSpace Ω]
    [m𝓧 : MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {Xtilde X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnull : IsSeqModelXDummyNullProcess Xtilde X Y Z ℱ P)
    {n : ℕ} (hn : 1 ≤ n)
    (d : Ω → 𝓧 × 𝓧 → ℝ)
    (hd : @StronglyMeasurable (Ω × (𝓧 × 𝓧)) ℝ _ ((pastYZFiltration ℱ Y Z n).prod inferInstance)
      (Function.uncurry d))
    (hd_anti : ∀ ω p, d ω (p.2, p.1) = -d ω p)
    (hint : Integrable (fun ω ↦ 1 + d ω (Xtilde n ω, X n ω)) P) :
    P[fun ω ↦ 1 + d ω (Xtilde n ω, X n ω) | ℱ (n - 1)] =ᵐ[P] 1 := by
  obtain ⟨hXtn, hXn, hYZn, hswap⟩ := hnull n hn
  let mYZ := pastYZFiltration ℱ Y Z n
  have hm_yz := pastYZFiltration_le_ambient ℱ hYZn
  have hT_m : @Measurable Ω (𝓧 × 𝓧) mΩ _ (fun ω ↦ (Xtilde n ω, X n ω)) :=
    (hXtn.mono (ℱ.le n) le_rfl).prodMk (hXn.mono (ℱ.le n) le_rfl)
  have hd_int : Integrable (fun ω ↦ d ω (Xtilde n ω, X n ω)) P := by
    have heq : (fun ω ↦ d ω (Xtilde n ω, X n ω)) =
        (fun ω ↦ 1 + d ω (Xtilde n ω, X n ω)) - (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [Pi.sub_apply]
    rw [heq]
    exact hint.sub (integrable_const 1)
  have hce_d := condExp_uncurry_ae_eq_integral_map_seq hm_yz hT_m hd hd_int
  have hce_zero : P[fun ω ↦ d ω (Xtilde n ω, X n ω) | mYZ] =ᵐ[P] 0 := by
    filter_upwards [hce_d, hswap] with ω h1 hsw
    have hslice : StronglyMeasurable (d ω) :=
      @StronglyMeasurable.of_uncurry_left Ω ℝ (𝓧 × 𝓧) _ mYZ inferInstance d hd ω
    let μpair : Measure (𝓧 × 𝓧) :=
      @Measure.map Ω (𝓧 × 𝓧) mΩ inferInstance (fun ω' ↦ (Xtilde n ω', X n ω'))
        (@condExpKernel Ω mΩ _ P _ mYZ ω)
    have hce_ω : P[fun ω ↦ d ω (Xtilde n ω, X n ω) | mYZ] ω = ∫ t, d ω t ∂μpair := h1
    have hsw_ω : μpair.map Prod.swap = μpair := hsw
    have hint_zero : ∫ p, d ω p ∂μpair = 0 := by
      have hswap_int : ∫ p, d ω p ∂μpair = ∫ p, d ω p.swap ∂μpair := by
        conv_lhs => rw [← hsw_ω]
        exact integral_map measurable_swap.aemeasurable hslice.aestronglyMeasurable
      have hneg_int : ∫ p, d ω p.swap ∂μpair = -(∫ p, d ω p ∂μpair) := by
        rw [← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun p ↦ hd_anti ω p)
      linarith
    rw [hce_ω, hint_zero]; rfl
  have hce_add : P[fun ω ↦ 1 + d ω (Xtilde n ω, X n ω) | mYZ] =ᵐ[P]
      (P[(1 : Ω → ℝ) | mYZ] + P[fun ω ↦ d ω (Xtilde n ω, X n ω) | mYZ]) :=
    condExp_add (integrable_const 1) hd_int mYZ
  have hcond_yz : P[fun ω ↦ 1 + d ω (Xtilde n ω, X n ω) | mYZ] =ᵐ[P] 1 := by
    have hc := condExp_const (μ := P) hm_yz (1 : ℝ)
    filter_upwards [hce_add, hce_zero] with ω hadd hz
    rw [hadd, Pi.add_apply, hz, Pi.zero_apply, add_zero]
    exact congrFun hc ω
  exact condExp_eq_one_of_pastYZ_condExp_eq_one hYZn hcond_yz

/-- **Sequential derandomized coin-betting (`seqCBRBProcess`) test martingale and e-process
guarantee** with `(ℱ (n - 1) ⊔ σ(Y n, Z n))`-measurable betting fractions `lamhat n`. -/
theorem isTestMartingale_seqCBRBProcess [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lamhat : ℕ → Ω → ℝ}
    {X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnull : IsSeqModelXNullProcess X Y Z ℱ P K)
    (hadp : StronglyAdapted ℱ (seqCBRBStep K mhat l lamhat X Y Z))
    (hF : ∀ n ≥ 1,
      @StronglyMeasurable (Ω × 𝓧) ℝ _ ((pastYZFiltration ℱ Y Z n).prod inferInstance)
        (Function.uncurry fun ω x' ↦ cbRBEVal K (mhat n ω) l (lamhat n ω) (x', Y n ω, Z n ω)))
    (hnn : ∀ n ≥ 1, 0 ≤ᵐ[P] seqCBRBStep K mhat l lamhat X Y Z n)
    (hint_step : ∀ n ≥ 1, Integrable (seqCBRBStep K mhat l lamhat X Y Z n) P)
    (hint_prod : ∀ n ≥ 1, Integrable
      (seqCBRBProcess K mhat l lamhat X Y Z (n - 1) * seqCBRBStep K mhat l lamhat X Y Z n) P)
    (hint_K : ∀ n ≥ 1, ∀ ω, Integrable (fun x' ↦ l (mhat n ω (x', Z n ω), Y n ω)) (K (Z n ω))) :
    IsTestMartingale (seqCBRBProcess K mhat l lamhat X Y Z) ℱ P := by
  refine testMartingale_cumProdProcess_of_condExp_one hadp hnn (fun n hn ↦ ?_) hint_step hint_prod
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine step_condExp_eq_one_of_seqModelXNull hnull hn _ (hF (k + 1) hn) (hint_step (k + 1) hn)
    (Eventually.of_forall fun ω ↦ ?_)
  simp only [cbRBEVal_def]
  have hsub_int : Integrable (fun x' ↦
      (∫ u, l (mhat (k + 1) ω (u, Z (k + 1) ω), Y (k + 1) ω) ∂K (Z (k + 1) ω)) -
        l (mhat (k + 1) ω (x', Z (k + 1) ω), Y (k + 1) ω)) (K (Z (k + 1) ω)) :=
    (integrable_const _).sub (hint_K (k + 1) hn ω)
  rw [integral_add (integrable_const 1) (hsub_int.const_mul (lamhat (k + 1) ω)),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sub (integrable_const _) (hint_K (k + 1) hn ω), integral_const, probReal_univ,
    one_smul, sub_self, mul_zero, add_zero]

/-- **Sequential derandomized coin-betting (`seqCBRBProcess`) e-process guarantee**. -/
theorem isEProcess_seqCBRBProcess [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lamhat : ℕ → Ω → ℝ}
    {X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [SigmaFiniteFiltration P ℱ]
    (hnull : IsSeqModelXNullProcess X Y Z ℱ P K)
    (hadp : StronglyAdapted ℱ (seqCBRBStep K mhat l lamhat X Y Z))
    (hF : ∀ n ≥ 1,
      @StronglyMeasurable (Ω × 𝓧) ℝ _ ((pastYZFiltration ℱ Y Z n).prod inferInstance)
        (Function.uncurry fun ω x' ↦ cbRBEVal K (mhat n ω) l (lamhat n ω) (x', Y n ω, Z n ω)))
    (hnn : ∀ n ≥ 1, 0 ≤ᵐ[P] seqCBRBStep K mhat l lamhat X Y Z n)
    (hint_step : ∀ n ≥ 1, Integrable (seqCBRBStep K mhat l lamhat X Y Z n) P)
    (hint_prod : ∀ n ≥ 1, Integrable
      (seqCBRBProcess K mhat l lamhat X Y Z (n - 1) * seqCBRBStep K mhat l lamhat X Y Z n) P)
    (hint_K : ∀ n ≥ 1, ∀ ω, Integrable (fun x' ↦ l (mhat n ω (x', Z n ω), Y n ω)) (K (Z n ω))) :
    IsEProcess (seqCBRBProcess K mhat l lamhat X Y Z) ℱ P :=
  (isTestMartingale_seqCBRBProcess hnull hadp hF hnn hint_step hint_prod hint_K).isEProcess

/-- **Sequential loss-capped coin-betting (`seqCBCapLossProcess`) test martingale guarantee** for
unbounded losses with `|lamhat n ω| ≤ 1` and `0 < Mhat n ω`. -/
theorem isTestMartingale_seqCBCapLossProcess [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lamhat Mhat : ℕ → Ω → ℝ}
    {X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnull : IsSeqModelXNullProcess X Y Z ℱ P K)
    (hadp : StronglyAdapted ℱ (seqCBCapLossStep K mhat l lamhat Mhat X Y Z))
    (hF : ∀ n ≥ 1,
      @StronglyMeasurable (Ω × 𝓧) ℝ _ ((pastYZFiltration ℱ Y Z n).prod inferInstance)
        (Function.uncurry fun ω x' ↦
          cbCapLossEVal K (mhat n ω) l (lamhat n ω) (Mhat n ω) (x', Y n ω, Z n ω)))
    (hnn : ∀ n ≥ 1, 0 ≤ᵐ[P] seqCBCapLossStep K mhat l lamhat Mhat X Y Z n)
    (hint_step : ∀ n ≥ 1, Integrable (seqCBCapLossStep K mhat l lamhat Mhat X Y Z n) P)
    (hint_prod : ∀ n ≥ 1, Integrable
      (seqCBCapLossProcess K mhat l lamhat Mhat X Y Z (n - 1) *
        seqCBCapLossStep K mhat l lamhat Mhat X Y Z n) P)
    (hint_K : ∀ n ≥ 1, ∀ ω,
      Integrable (fun x' ↦ min (l (mhat n ω (x', Z n ω), Y n ω)) (Mhat n ω)) (K (Z n ω))) :
    IsTestMartingale (seqCBCapLossProcess K mhat l lamhat Mhat X Y Z) ℱ P := by
  refine testMartingale_cumProdProcess_of_condExp_one hadp hnn (fun n hn ↦ ?_) hint_step hint_prod
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine step_condExp_eq_one_of_seqModelXNull hnull hn _ (hF (k + 1) hn) (hint_step (k + 1) hn)
    (Eventually.of_forall fun ω ↦ ?_)
  simp only [cbCapLossEVal_def]
  have hsub_int : Integrable (fun x' ↦
      (∫ u, min (l (mhat (k + 1) ω (u, Z (k + 1) ω), Y (k + 1) ω)) (Mhat (k + 1) ω)
        ∂K (Z (k + 1) ω)) -
        min (l (mhat (k + 1) ω (x', Z (k + 1) ω), Y (k + 1) ω)) (Mhat (k + 1) ω))
      (K (Z (k + 1) ω)) :=
    (integrable_const _).sub (hint_K (k + 1) hn ω)
  rw [integral_add (integrable_const 1) (hsub_int.const_mul (lamhat (k + 1) ω / Mhat (k + 1) ω)),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sub (integrable_const _) (hint_K (k + 1) hn ω), integral_const, probReal_univ,
    one_smul, sub_self, mul_zero, add_zero]

/-- **Sequential loss-capped coin-betting (`seqCBCapLossProcess`) e-process guarantee**. -/
theorem isEProcess_seqCBCapLossProcess [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lamhat Mhat : ℕ → Ω → ℝ}
    {X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [SigmaFiniteFiltration P ℱ]
    (hnull : IsSeqModelXNullProcess X Y Z ℱ P K)
    (hadp : StronglyAdapted ℱ (seqCBCapLossStep K mhat l lamhat Mhat X Y Z))
    (hF : ∀ n ≥ 1,
      @StronglyMeasurable (Ω × 𝓧) ℝ _ ((pastYZFiltration ℱ Y Z n).prod inferInstance)
        (Function.uncurry fun ω x' ↦
          cbCapLossEVal K (mhat n ω) l (lamhat n ω) (Mhat n ω) (x', Y n ω, Z n ω)))
    (hnn : ∀ n ≥ 1, 0 ≤ᵐ[P] seqCBCapLossStep K mhat l lamhat Mhat X Y Z n)
    (hint_step : ∀ n ≥ 1, Integrable (seqCBCapLossStep K mhat l lamhat Mhat X Y Z n) P)
    (hint_prod : ∀ n ≥ 1, Integrable
      (seqCBCapLossProcess K mhat l lamhat Mhat X Y Z (n - 1) *
        seqCBCapLossStep K mhat l lamhat Mhat X Y Z n) P)
    (hint_K : ∀ n ≥ 1, ∀ ω,
      Integrable (fun x' ↦ min (l (mhat n ω (x', Z n ω), Y n ω)) (Mhat n ω)) (K (Z n ω))) :
    IsEProcess (seqCBCapLossProcess K mhat l lamhat Mhat X Y Z) ℱ P :=
  (isTestMartingale_seqCBCapLossProcess hnull hadp hF hnn hint_step hint_prod hint_K).isEProcess

/-- **Sequential randomized coin-betting (`seqCBProcess`) test martingale guarantee** under
`IsSeqModelXDummyNullProcess` with `(ℱ (n - 1) ⊔ σ(Y n, Z n))`-measurable predictors and bets. -/
theorem isTestMartingale_seqCBProcess [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lamhat : ℕ → Ω → ℝ}
    {Xtilde X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnull : IsSeqModelXDummyNullProcess Xtilde X Y Z ℱ P)
    (hadp : StronglyAdapted ℱ (seqCBStep mhat l lamhat Xtilde X Y Z))
    (hd : ∀ n ≥ 1,
      @StronglyMeasurable (Ω × (𝓧 × 𝓧)) ℝ _ ((pastYZFiltration ℱ Y Z n).prod inferInstance)
        (Function.uncurry fun ω (p : 𝓧 × 𝓧) ↦
          lamhat n ω * (l (mhat n ω (p.1, Z n ω), Y n ω) - l (mhat n ω (p.2, Z n ω), Y n ω))))
    (hnn : ∀ n ≥ 1, 0 ≤ᵐ[P] seqCBStep mhat l lamhat Xtilde X Y Z n)
    (hint_step : ∀ n ≥ 1, Integrable (seqCBStep mhat l lamhat Xtilde X Y Z n) P)
    (hint_prod : ∀ n ≥ 1, Integrable
      (seqCBProcess mhat l lamhat Xtilde X Y Z (n - 1) * seqCBStep mhat l lamhat Xtilde X Y Z n)
      P) :
    IsTestMartingale (seqCBProcess mhat l lamhat Xtilde X Y Z) ℱ P := by
  refine testMartingale_cumProdProcess_of_condExp_one hadp hnn (fun n hn ↦ ?_) hint_step hint_prod
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine step_condExp_eq_one_of_seqModelXDummyNull hnull hn _ (hd (k + 1) hn)
    (fun ω p ↦ by ring) ?_
  have hint_k := hint_step (k + 1) hn
  change Integrable (fun ω ↦ 1 + lamhat (k + 1) ω *
    (l (mhat (k + 1) ω (Xtilde (k + 1) ω, Z (k + 1) ω), Y (k + 1) ω) -
      l (mhat (k + 1) ω (X (k + 1) ω, Z (k + 1) ω), Y (k + 1) ω))) P at hint_k
  exact hint_k

/-- **Sequential randomized coin-betting (`seqCBProcess`) e-process guarantee**. -/
theorem isEProcess_seqCBProcess [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lamhat : ℕ → Ω → ℝ}
    {Xtilde X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [SigmaFiniteFiltration P ℱ]
    (hnull : IsSeqModelXDummyNullProcess Xtilde X Y Z ℱ P)
    (hadp : StronglyAdapted ℱ (seqCBStep mhat l lamhat Xtilde X Y Z))
    (hd : ∀ n ≥ 1,
      @StronglyMeasurable (Ω × (𝓧 × 𝓧)) ℝ _ ((pastYZFiltration ℱ Y Z n).prod inferInstance)
        (Function.uncurry fun ω (p : 𝓧 × 𝓧) ↦
          lamhat n ω * (l (mhat n ω (p.1, Z n ω), Y n ω) - l (mhat n ω (p.2, Z n ω), Y n ω))))
    (hnn : ∀ n ≥ 1, 0 ≤ᵐ[P] seqCBStep mhat l lamhat Xtilde X Y Z n)
    (hint_step : ∀ n ≥ 1, Integrable (seqCBStep mhat l lamhat Xtilde X Y Z n) P)
    (hint_prod : ∀ n ≥ 1, Integrable
      (seqCBProcess mhat l lamhat Xtilde X Y Z (n - 1) * seqCBStep mhat l lamhat Xtilde X Y Z n)
      P) :
    IsEProcess (seqCBProcess mhat l lamhat Xtilde X Y Z) ℱ P :=
  (isTestMartingale_seqCBProcess hnull hadp hd hnn hint_step hint_prod).isEProcess

/-- **Sequential difference-clipped coin-betting (`seqCBClipProcess`) test
martingale guarantee** under `IsSeqModelXDummyNullProcess`. -/
theorem isTestMartingale_seqCBClipProcess [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lamhat Mhat : ℕ → Ω → ℝ}
    {Xtilde X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnull : IsSeqModelXDummyNullProcess Xtilde X Y Z ℱ P)
    (hadp : StronglyAdapted ℱ (seqCBClipStep mhat l lamhat Mhat Xtilde X Y Z))
    (hd : ∀ n ≥ 1,
      @StronglyMeasurable (Ω × (𝓧 × 𝓧)) ℝ _ ((pastYZFiltration ℱ Y Z n).prod inferInstance)
        (Function.uncurry fun ω (p : 𝓧 × 𝓧) ↦
          (lamhat n ω / Mhat n ω) *
            max (min (l (mhat n ω (p.1, Z n ω), Y n ω) - l (mhat n ω (p.2, Z n ω), Y n ω))
              (Mhat n ω)) (-Mhat n ω)))
    (hM_nn : ∀ n ≥ 1, ∀ ω, 0 ≤ Mhat n ω)
    (hnn : ∀ n ≥ 1, 0 ≤ᵐ[P] seqCBClipStep mhat l lamhat Mhat Xtilde X Y Z n)
    (hint_step : ∀ n ≥ 1, Integrable (seqCBClipStep mhat l lamhat Mhat Xtilde X Y Z n) P)
    (hint_prod : ∀ n ≥ 1, Integrable
      (seqCBClipProcess mhat l lamhat Mhat Xtilde X Y Z (n - 1) *
        seqCBClipStep mhat l lamhat Mhat Xtilde X Y Z n) P) :
    IsTestMartingale (seqCBClipProcess mhat l lamhat Mhat Xtilde X Y Z) ℱ P := by
  refine testMartingale_cumProdProcess_of_condExp_one hadp hnn (fun n hn ↦ ?_) hint_step hint_prod
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine step_condExp_eq_one_of_seqModelXDummyNull hnull hn _ (hd (k + 1) hn) (fun ω p ↦ ?_) ?_
  · have hM := hM_nn (k + 1) hn ω
    have hsub : l (mhat (k + 1) ω (p.2, Z (k + 1) ω), Y (k + 1) ω) -
        l (mhat (k + 1) ω (p.1, Z (k + 1) ω), Y (k + 1) ω) =
        -(l (mhat (k + 1) ω (p.1, Z (k + 1) ω), Y (k + 1) ω) -
          l (mhat (k + 1) ω (p.2, Z (k + 1) ω), Y (k + 1) ω)) := by ring
    rw [hsub]
    set u := l (mhat (k + 1) ω (p.1, Z (k + 1) ω), Y (k + 1) ω) -
      l (mhat (k + 1) ω (p.2, Z (k + 1) ω), Y (k + 1) ω)
    have hclip : max (min (-u) (Mhat (k + 1) ω)) (-Mhat (k + 1) ω) =
        -max (min u (Mhat (k + 1) ω)) (-Mhat (k + 1) ω) := by
      rcases le_total u (-Mhat (k + 1) ω) with h1 | h1
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left (by linarith),
          max_eq_right h1, neg_neg]
      · rcases le_total u (Mhat (k + 1) ω) with h2 | h2
        · rw [min_eq_left (by linarith), max_eq_left (by linarith), min_eq_left h2, max_eq_left h1]
        · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right h2,
            max_eq_left (by linarith)]
    rw [hclip, mul_neg]
  · have hint_k := hint_step (k + 1) hn
    change Integrable (fun ω ↦ 1 + (lamhat (k + 1) ω / Mhat (k + 1) ω) *
      max (min (l (mhat (k + 1) ω (Xtilde (k + 1) ω, Z (k + 1) ω), Y (k + 1) ω) -
        l (mhat (k + 1) ω (X (k + 1) ω, Z (k + 1) ω), Y (k + 1) ω)) (Mhat (k + 1) ω))
        (-Mhat (k + 1) ω)) P at hint_k
    exact hint_k

/-- **Sequential difference-clipped coin-betting (`seqCBClipProcess`) e-process
guarantee**. -/
theorem isEProcess_seqCBClipProcess [StandardBorelSpace Ω]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lamhat Mhat : ℕ → Ω → ℝ}
    {Xtilde X : ℕ → Ω → 𝓧} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    [SigmaFiniteFiltration P ℱ]
    (hnull : IsSeqModelXDummyNullProcess Xtilde X Y Z ℱ P)
    (hadp : StronglyAdapted ℱ (seqCBClipStep mhat l lamhat Mhat Xtilde X Y Z))
    (hd : ∀ n ≥ 1,
      @StronglyMeasurable (Ω × (𝓧 × 𝓧)) ℝ _ ((pastYZFiltration ℱ Y Z n).prod inferInstance)
        (Function.uncurry fun ω (p : 𝓧 × 𝓧) ↦
          (lamhat n ω / Mhat n ω) *
            max (min (l (mhat n ω (p.1, Z n ω), Y n ω) - l (mhat n ω (p.2, Z n ω), Y n ω))
              (Mhat n ω)) (-Mhat n ω)))
    (hM_nn : ∀ n ≥ 1, ∀ ω, 0 ≤ Mhat n ω)
    (hnn : ∀ n ≥ 1, 0 ≤ᵐ[P] seqCBClipStep mhat l lamhat Mhat Xtilde X Y Z n)
    (hint_step : ∀ n ≥ 1, Integrable (seqCBClipStep mhat l lamhat Mhat Xtilde X Y Z n) P)
    (hint_prod : ∀ n ≥ 1, Integrable
      (seqCBClipProcess mhat l lamhat Mhat Xtilde X Y Z (n - 1) *
        seqCBClipStep mhat l lamhat Mhat Xtilde X Y Z n) P) :
    IsEProcess (seqCBClipProcess mhat l lamhat Mhat Xtilde X Y Z) ℱ P :=
  (isTestMartingale_seqCBClipProcess hnull hadp hd hM_nn hnn hint_step hint_prod).isEProcess

end SequentialCoinBetting

/-! ### 3. Derandomized exponential e-variable with original `X` included -/

section DerandomizedExpEVariable

variable {𝓧 𝓨 𝓨' 𝓩 : Type*}

/-- **Derandomized exponential e-variable** (`\label{app:algo}`, paragraph *Derandomization in
practice*): estimates the model-X normalizing denominator by averaging over `B` resamples
`xtilde : Fin B → 𝓧` together with the original observation `x : 𝓧`. -/
@[expose] noncomputable def derandExpEVal (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (η : ℝ) (B : ℕ)
    (x : 𝓧) (xtilde : Fin B → 𝓧) (y : 𝓨) (z : 𝓩) : ℝ :=
  Real.exp (-η * l (m (x, z), y)) /
    ((1 / (B + 1 : ℝ)) *
      (Real.exp (-η * l (m (x, z), y)) + ∑ b : Fin B, Real.exp (-η * l (m (xtilde b, z), y))))

/-- Definitional expansion of `derandExpEVal`. -/
lemma derandExpEVal_def (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (η : ℝ) (B : ℕ)
    (x : 𝓧) (xtilde : Fin B → 𝓧) (y : 𝓨) (z : 𝓩) :
    derandExpEVal m l η B x xtilde y z =
      Real.exp (-η * l (m (x, z), y)) /
        ((1 / (B + 1 : ℝ)) *
          (Real.exp (-η * l (m (x, z), y)) +
            ∑ b : Fin B, Real.exp (-η * l (m (xtilde b, z), y)))) :=
  rfl

/-- Strict positivity of `derandExpEVal`. -/
theorem derandExpEVal_pos (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (η : ℝ) (B : ℕ)
    (x : 𝓧) (xtilde : Fin B → 𝓧) (y : 𝓨) (z : 𝓩) :
    0 < derandExpEVal m l η B x xtilde y z := by
  rw [derandExpEVal_def]
  refine div_pos (Real.exp_pos _) (mul_pos (by positivity) ?_)
  exact add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- Rewriting `derandExpEVal` via the concatenated `(B + 1)`-tuple `v = Fin.cons x xtilde`. -/
@[simp, grind =]
lemma derandExpEVal_eq_finCons (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (η : ℝ) (B : ℕ)
    (x : 𝓧) (xtilde : Fin B → 𝓧) (y : 𝓨) (z : 𝓩) :
    derandExpEVal m l η B x xtilde y z =
      (B + 1 : ℝ) * Real.exp (-η * l (m ((@Fin.cons B (fun _ ↦ 𝓧) x xtilde) 0, z), y)) /
        ∑ j : Fin (B + 1), Real.exp (-η * l (m ((@Fin.cons B (fun _ ↦ 𝓧) x xtilde) j, z), y)) := by
  rw [derandExpEVal_def, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hB : (B : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hB]

private lemma sum_derand_eq_card (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (η : ℝ) (B : ℕ)
    (v : Fin (B + 1) → 𝓧) (y : 𝓨) (z : 𝓩) :
    ∑ j : Fin (B + 1),
        derandExpEVal m l η B ((v ∘ Equiv.swap 0 j) 0)
          (fun b ↦ (v ∘ Equiv.swap 0 j) b.succ) y z = (B + 1 : ℝ) := by
  let S := ∑ i : Fin (B + 1), Real.exp (-η * l (m (v i, z), y))
  have hS_pos : 0 < S := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hterm : ∀ j : Fin (B + 1),
      derandExpEVal m l η B ((v ∘ Equiv.swap 0 j) 0)
        (fun b ↦ (v ∘ Equiv.swap 0 j) b.succ) y z =
      (B + 1 : ℝ) * Real.exp (-η * l (m (v j, z), y)) / S := fun j ↦ by
    have hcons : (@Fin.cons B (fun _ ↦ 𝓧) ((v ∘ Equiv.swap 0 j) 0)
        (fun b : Fin B ↦ (v ∘ Equiv.swap 0 j) b.succ)) = v ∘ Equiv.swap 0 j := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [derandExpEVal_eq_finCons, hcons]
    have h0 : (v ∘ Equiv.swap 0 j) 0 = v j := by simp
    have hsum : ∑ i : Fin (B + 1), Real.exp (-η * l (m ((v ∘ Equiv.swap 0 j) i, z), y)) = S := by
      refine Equiv.sum_comp (Equiv.swap (0 : Fin (B + 1)) j)
        (fun i ↦ Real.exp (-η * l (m (v i, z), y)))
    rw [h0, hsum]
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
  change (B + 1 : ℝ) * S / S = (B + 1 : ℝ)
  exact mul_div_cancel_right₀ _ hS_pos.ne'

/-- **Exact expectation `1` of `derandExpEVal`** under any `B`-conditionally exchangeable null
measure `P ∈ condExchNull B` (identifying `v 0` with `X` and `v b.succ` with `Xtilde b`). -/
theorem integral_derandExpEVal_eq_one [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓨'] [MeasurableSpace 𝓩]
    (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (η : ℝ) (B : ℕ)
    (hm : Measurable m) (hl : Measurable l)
    {P : Measure ((Fin (B + 1) → 𝓧) × 𝓨 × 𝓩)} (hP : P ∈ condExchNull B) :
    ∫ p : (Fin (B + 1) → 𝓧) × 𝓨 × 𝓩,
      derandExpEVal m l η B (p.1 0) (fun b ↦ p.1 b.succ) p.2.1 p.2.2 ∂P = 1 := by
  obtain ⟨hprob, hexch⟩ := hP
  let E : (Fin (B + 1) → 𝓧) × 𝓨 × 𝓩 → ℝ :=
    fun p ↦ derandExpEVal m l η B (p.1 0) (fun b ↦ p.1 b.succ) p.2.1 p.2.2
  have hE_m : Measurable E := by
    refine (Measurable.exp (measurable_const.mul
      (hl.comp ((hm.comp ((measurable_pi_apply 0).comp measurable_fst |>.prodMk
        (measurable_snd.comp measurable_snd))).prodMk (measurable_fst.comp measurable_snd))))).div
      (measurable_const.mul ((Measurable.exp (measurable_const.mul
        (hl.comp ((hm.comp ((measurable_pi_apply 0).comp measurable_fst |>.prodMk
          (measurable_snd.comp measurable_snd))).prodMk (measurable_fst.comp measurable_snd))))).add
        (Finset.measurable_sum Finset.univ fun b _ ↦ Measurable.exp (measurable_const.mul
          (hl.comp ((hm.comp ((measurable_pi_apply b.succ).comp measurable_fst |>.prodMk
            (measurable_snd.comp measurable_snd))).prodMk (measurable_fst.comp measurable_snd)))))))
  have hE_bdd : ∀ p, |E p| ≤ B + 1 := fun p ↦ by
    have hpos : 0 < E p := derandExpEVal_pos m l η B (p.1 0) (fun b ↦ p.1 b.succ) p.2.1 p.2.2
    rw [abs_of_pos hpos]
    have hcons : (@Fin.cons B (fun _ ↦ 𝓧) (p.1 0) (fun b : Fin B ↦ p.1 b.succ)) = p.1 := by
      ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    dsimp only [E]
    rw [derandExpEVal_eq_finCons, hcons]
    have hnum_le : Real.exp (-η * l (m (p.1 0, p.2.2), p.2.1)) ≤
        ∑ j : Fin (B + 1), Real.exp (-η * l (m (p.1 j, p.2.2), p.2.1)) :=
      Finset.single_le_sum (f := fun j : Fin (B + 1) ↦ Real.exp (-η * l (m (p.1 j, p.2.2), p.2.1)))
        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (0 : Fin (B + 1)))
    have hden_pos : 0 < ∑ j : Fin (B + 1), Real.exp (-η * l (m (p.1 j, p.2.2), p.2.1)) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    exact (div_le_iff₀ hden_pos).mpr (mul_le_mul_of_nonneg_left hnum_le (by positivity))
  have hE_int : Integrable E P :=
    Integrable.of_bound hE_m.aestronglyMeasurable (B + 1) (Eventually.of_forall hE_bdd)
  have hperm_eq : ∀ j : Fin (B + 1),
      ∫ p : (Fin (B + 1) → 𝓧) × 𝓨 × 𝓩, E (p.1 ∘ Equiv.swap 0 j, p.2) ∂P =
        ∫ p : (Fin (B + 1) → 𝓧) × 𝓨 × 𝓩, E p ∂P := fun j ↦ by
    have hpm : Measurable (fun p : (Fin (B + 1) → 𝓧) × 𝓨 × 𝓩 ↦
        (p.1 ∘ Equiv.swap 0 j, p.2)) :=
      (Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
    conv_rhs => rw [← hexch (Equiv.swap 0 j)]
    exact (integral_map hpm.aemeasurable hE_m.aestronglyMeasurable).symm
  have hsum_int :
      ∑ j : Fin (B + 1), ∫ p : (Fin (B + 1) → 𝓧) × 𝓨 × 𝓩, E (p.1 ∘ Equiv.swap 0 j, p.2) ∂P =
        ∫ p : (Fin (B + 1) → 𝓧) × 𝓨 × 𝓩,
          ∑ j : Fin (B + 1), E (p.1 ∘ Equiv.swap 0 j, p.2) ∂P := by
    refine (integral_finsetSum Finset.univ fun j _ ↦ ?_).symm
    have hpm : Measurable (fun p : (Fin (B + 1) → 𝓧) × 𝓨 × 𝓩 ↦
        (p.1 ∘ Equiv.swap 0 j, p.2)) :=
      (Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
    exact Integrable.of_bound (hE_m.comp hpm).aestronglyMeasurable (B + 1)
      (Eventually.of_forall fun p ↦ hE_bdd _)
  have hsum_val : ∫ p : (Fin (B + 1) → 𝓧) × 𝓨 × 𝓩,
      ∑ j : Fin (B + 1), E (p.1 ∘ Equiv.swap 0 j, p.2) ∂P = (B + 1 : ℝ) := by
    have hcongr : (fun p : (Fin (B + 1) → 𝓧) × 𝓨 × 𝓩 ↦
        ∑ j : Fin (B + 1), E (p.1 ∘ Equiv.swap 0 j, p.2)) = fun _ ↦ (B + 1 : ℝ) := by
      ext p; exact sum_derand_eq_card m l η B p.1 p.2.1 p.2.2
    rw [hcongr, integral_const, probReal_univ, one_smul]
  have hsum_lhs :
      ∑ j : Fin (B + 1), ∫ p : (Fin (B + 1) → 𝓧) × 𝓨 × 𝓩, E (p.1 ∘ Equiv.swap 0 j, p.2) ∂P =
        (B + 1 : ℝ) * ∫ p : (Fin (B + 1) → 𝓧) × 𝓨 × 𝓩, E p ∂P := by
    simp_rw [hperm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
  have hB : (B : ℝ) + 1 ≠ 0 := by positivity
  exact mul_left_cancel₀ hB (by
    rw [mul_one]
    exact hsum_lhs.symm.trans (hsum_int.trans hsum_val))

/-- **Validity (`IsEVariableFor`) of `derandExpEVal` under `condExchNull B`**. -/
theorem isEVariableFor_derandExpEVal [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓨'] [MeasurableSpace 𝓩]
    (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (η : ℝ) (B : ℕ)
    (hm : Measurable m) (hl : Measurable l) :
    IsEVariableFor (fun p : (Fin (B + 1) → 𝓧) × 𝓨 × 𝓩 ↦
      derandExpEVal m l η B (p.1 0) (fun b ↦ p.1 b.succ) p.2.1 p.2.2) (condExchNull B) :=
  fun P hP ↦ by
  have hprob := hP.1
  have hint_eq := integral_derandExpEVal_eq_one m l η B hm hl hP
  have hm_fun : Measurable (fun p : (Fin (B + 1) → 𝓧) × 𝓨 × 𝓩 ↦
      derandExpEVal m l η B (p.1 0) (fun b ↦ p.1 b.succ) p.2.1 p.2.2) := by
    refine (Measurable.exp (measurable_const.mul
      (hl.comp ((hm.comp ((measurable_pi_apply 0).comp measurable_fst |>.prodMk
        (measurable_snd.comp measurable_snd))).prodMk (measurable_fst.comp measurable_snd))))).div
      (measurable_const.mul ((Measurable.exp (measurable_const.mul
        (hl.comp ((hm.comp ((measurable_pi_apply 0).comp measurable_fst |>.prodMk
          (measurable_snd.comp measurable_snd))).prodMk (measurable_fst.comp measurable_snd))))).add
        (Finset.measurable_sum Finset.univ fun b _ ↦ Measurable.exp (measurable_const.mul
          (hl.comp ((hm.comp ((measurable_pi_apply b.succ).comp measurable_fst |>.prodMk
            (measurable_snd.comp measurable_snd))).prodMk (measurable_fst.comp measurable_snd)))))))
  refine ⟨Integrable.of_bound hm_fun.aestronglyMeasurable (B + 1) (Eventually.of_forall fun p ↦ ?_),
    Eventually.of_forall fun p ↦
      (derandExpEVal_pos m l η B (p.1 0) (fun b ↦ p.1 b.succ) p.2.1 p.2.2).le, hint_eq.le⟩
  have hpos := derandExpEVal_pos m l η B (p.1 0) (fun b ↦ p.1 b.succ) p.2.1 p.2.2
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  have hcons : (@Fin.cons B (fun _ ↦ 𝓧) (p.1 0) (fun b : Fin B ↦ p.1 b.succ)) = p.1 := by
    ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  rw [derandExpEVal_eq_finCons, hcons]
  have hnum_le : Real.exp (-η * l (m (p.1 0, p.2.2), p.2.1)) ≤
      ∑ j : Fin (B + 1), Real.exp (-η * l (m (p.1 j, p.2.2), p.2.1)) :=
    Finset.single_le_sum (f := fun j : Fin (B + 1) ↦ Real.exp (-η * l (m (p.1 j, p.2.2), p.2.1)))
      (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (0 : Fin (B + 1)))
  have hden_pos : 0 < ∑ j : Fin (B + 1), Real.exp (-η * l (m (p.1 j, p.2.2), p.2.1)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  exact (div_le_iff₀ hden_pos).mpr (mul_le_mul_of_nonneg_left hnum_le (by positivity))

end DerandomizedExpEVariable

end Papers.arxiv_2610_11388
