module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell C. Siegel, "The Hydra Map and Numen
   Formalisms for Collatz-Type Problems", arXiv:2601.17030 (v4),
   https://arxiv.org/abs/2601.17030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2601_17030.HydraDefs
public import Papers.arxiv_2601_17030.NumenExtension
public import Papers.arxiv_2601_17030.PAdicRing
public import Papers.arxiv_2601_17030.PadicFourier

import all Papers.arxiv_2601_17030.HydraDefs
import all Papers.arxiv_2601_17030.NumenExtension
import all Papers.arxiv_2601_17030.PAdicRing
import all Papers.arxiv_2601_17030.PadicFourier
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Section 7b: Wiener Algebra, Self-Similar Measure, Uniqueness, and Pushforward Domain

Formalizes Section 7b (`Hydra_Map_Formalism.tex:1924-2024`) of Maxwell C. Siegel, *The Hydra Map
and Numen Formalisms for Collatz-Type Problems* (`arXiv:2601.17030v4`), together with a
counterexample showing that eq. (1980) requires $f \in L^1(K_\ell, \mu_{H,\ell})$ rather than
Haar-$L^1$ equivalence classes $L^1(K_\ell, dz)$.

## Main declarations

- `localFT`, `localIFT`, `IsInWienerAlgebra`, `IsInWienerAlgebraOn`, `localConv`, `wienerNorm`:
  local Fourier transform, Wiener algebra $W(K_\ell, \mathbb{C})$ and $W(S, \mathbb{C})$,
  convolution, and the Wiener norm (Defn L1935–1952).
- `IsInWienerAlgebra.continuous`, `IsInWienerAlgebra.add`, `IsInWienerAlgebra.smul`,
  `IsInWienerAlgebra.mul`, `norm_apply_le_wienerNorm`, `wienerNorm_mul_le`: continuity, boundedness,
  and Banach-algebra properties of $W(K_\ell, \mathbb{C})$.
- `wienerFunctional`, `wienerFunctional_eq_integral_pushforward`, `wienerFunctional_nonneg`,
  `wienerFunctional_selfSimilar`: the Wiener linear functional (eq. 1962), Parseval/Fubini identity
  (L1995–2003), positivity (L2007–2010), and direct self-similarity on $W(K_\ell, \mathbb{C})$
  (L1984–1991).
- `selfSimilarMeasure`, `instIsProbabilityMeasureSelfSimilarMeasure`,
  `integral_char_selfSimilarMeasure`, `integral_selfSimilarMeasure_eq_wienerFunctional`,
  `numenPositiveLinearMap`, `rieszMeasure_eq_selfSimilarMeasure`,
  `integral_selfSimilarMeasure_eq_integral_pAdicHaar`, `branchMapL`,
  `selfSimilarMeasure_eq_avg_map`, `integral_selfSimilarMeasure_eq_avg_sum`,
  `eq_selfSimilarMeasure_of_selfSimilar`: Proposition `prop:self-similarity of d mu_H`
  (L1957–2021), including Riesz–Markov–Kakutani representation and uniqueness among all
  self-similar Borel probability measures on any complete normed field $L$.
- `zeroNumenHydra`, `pushforward_integral_L1_haar_counterexample`: concrete counterexample showing
  eq. (1980) is not well-defined on Haar-$L^1(K_\ell, dz)$ equivalence classes.
-/

public section
namespace Papers.arxiv_2601_17030
open Filter MeasureTheory Set
open PAdicBase (apprPow cosetBall digit pAdicHaar shift)
open scoped BoundedContinuousFunction CompactlySupported ENNReal

/-! ### 1. Local Fourier Transform and Wiener Algebra `W(K_ℓ, ℂ)` -/
section WienerAlgebra
variable {L : Type*} [NormedField L] [MeasurableSpace L]
/-- Local Fourier transform `f̂(w) = ∫ z, f z * ψ (-(w * z)) ∂μL` (L1930). -/
noncomputable def localFT (ψ : AddChar L ℂ) (μL : Measure L) (f : L → ℂ) (w : L) : ℂ :=
  ∫ z, f z * ψ (-(w * z)) ∂μL
/-- Local inverse Fourier transform `∫ w, g w * ψ (w * z) ∂μL` (eq. 1939). -/
noncomputable def localIFT (ψ : AddChar L ℂ) (μL : Measure L) (g : L → ℂ) (z : L) : ℂ :=
  ∫ w, g w * ψ (w * z) ∂μL
/-- Membership in the Wiener algebra `W(K_ℓ, ℂ)` of functions represented as the inverse Fourier
transform of an `L¹(μL)` function (Defn L1935–1946). -/
def IsInWienerAlgebra (ψ : AddChar L ℂ) (μL : Measure L) (φ : L → ℂ) : Prop :=
  ∃ g : L → ℂ, Integrable g μL ∧ ∀ z : L, φ z = localIFT ψ μL g z
/-- Subspace `W(S, ℂ)` of `W(K_ℓ, ℂ)` consisting of functions whose support lies in `S`;
specializes at `S = 𝒪[L]` to `W(𝒪_{K_ℓ}, ℂ)` (Defn L1948–1951). -/
def IsInWienerAlgebraOn (ψ : AddChar L ℂ) (μL : Measure L) (S : Set L) (φ : L → ℂ) : Prop :=
  IsInWienerAlgebra ψ μL φ ∧ Function.support φ ⊆ S
/-- Additive convolution `(g₁ ★ g₂)(w) = ∫ t, g₁ t * g₂ (w - t) ∂μL` on `(L, μL)`. -/
noncomputable def localConv (μL : Measure L) (g₁ g₂ : L → ℂ) (w : L) : ℂ :=
  ∫ t, g₁ t * g₂ (w - t) ∂μL
/-- Wiener norm `‖φ‖_{W(K_ℓ, ℂ)} = inf {∫ ‖g‖ ∂μL | g ∈ L¹(μL), φ = localIFT ψ μL g}`
(eq. 1946). -/
noncomputable def wienerNorm (ψ : AddChar L ℂ) (μL : Measure L) (φ : L → ℂ) : ℝ :=
  sInf {r : ℝ | ∃ g : L → ℂ, Integrable g μL ∧ (∀ z : L, φ z = localIFT ψ μL g z) ∧
    r = ∫ w, ‖g w‖ ∂μL}
private lemma wienerNormSet_bddBelow (ψ : AddChar L ℂ) (μL : Measure L) (φ : L → ℂ) :
    BddBelow {r : ℝ | ∃ g : L → ℂ, Integrable g μL ∧ (∀ z : L, φ z = localIFT ψ μL g z) ∧
      r = ∫ w, ‖g w‖ ∂μL} :=
  ⟨0, by rintro r ⟨g, _, _, rfl⟩; exact integral_nonneg fun _ ↦ norm_nonneg _⟩
lemma wienerNorm_nonneg (ψ : AddChar L ℂ) (μL : Measure L) (φ : L → ℂ) :
    0 ≤ wienerNorm ψ μL φ := by
  by_cases hne : {r : ℝ | ∃ g : L → ℂ, Integrable g μL ∧ (∀ z : L, φ z = localIFT ψ μL g z) ∧
      r = ∫ w, ‖g w‖ ∂μL}.Nonempty
  · exact le_csInf hne fun r ⟨g, _, _, hr⟩ ↦ hr ▸ integral_nonneg fun _ ↦ norm_nonneg _
  · rw [wienerNorm, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
lemma wienerNorm_le_integral_norm {ψ : AddChar L ℂ} {μL : Measure L} {φ g : L → ℂ}
    (hg : Integrable g μL) (hφ : ∀ z : L, φ z = localIFT ψ μL g z) :
    wienerNorm ψ μL φ ≤ ∫ w, ‖g w‖ ∂μL :=
  csInf_le (wienerNormSet_bddBelow ψ μL φ) ⟨g, hg, hφ, rfl⟩
lemma norm_localIFT_le_integral_norm {ψ : AddChar L ℂ} (hψ_unit : ∀ x : L, ‖ψ x‖ = 1)
    (μL : Measure L) (g : L → ℂ) (z : L) :
    ‖localIFT ψ μL g z‖ ≤ ∫ w, ‖g w‖ ∂μL :=
  (norm_integral_le_integral_norm _).trans_eq <|
    integral_congr_ae (Eventually.of_forall fun w ↦ by dsimp only; rw [norm_mul, hψ_unit, mul_one])
/-- Uniform bound: `‖φ z‖ ≤ wienerNorm ψ μL φ` for every `φ ∈ W(K_ℓ, ℂ)` and `z ∈ L`. -/
theorem norm_apply_le_wienerNorm {ψ : AddChar L ℂ} (hψ_unit : ∀ x : L, ‖ψ x‖ = 1)
    {μL : Measure L} {φ : L → ℂ} (hφ : IsInWienerAlgebra ψ μL φ) (z : L) :
    ‖φ z‖ ≤ wienerNorm ψ μL φ := by
  obtain ⟨g₀, hg₀, hrep₀⟩ := hφ
  refine le_csInf ⟨∫ w, ‖g₀ w‖ ∂μL, g₀, hg₀, hrep₀, rfl⟩ ?_
  rintro r ⟨g, _, hrep, rfl⟩; rw [hrep z]; exact norm_localIFT_le_integral_norm hψ_unit μL g z
private lemma integrable_mul_addChar [BorelSpace L] {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ)
    (hψ_unit : ∀ x : L, ‖ψ x‖ = 1) {μL : Measure L} {g : L → ℂ} (hg : Integrable g μL) (z : L) :
    Integrable (fun w ↦ g w * ψ (w * z)) μL :=
  hg.norm.mono'
    (hg.aestronglyMeasurable.mul
      (hψ_cont.comp (continuous_id.mul continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun w ↦ by rw [norm_mul, hψ_unit, mul_one])
/-- Every function in the Wiener algebra `W(K_ℓ, ℂ)` is continuous. -/
theorem IsInWienerAlgebra.continuous [BorelSpace L] {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ)
    (hψ_unit : ∀ x : L, ‖ψ x‖ = 1) {μL : Measure L} {φ : L → ℂ}
    (hφ : IsInWienerAlgebra ψ μL φ) : Continuous φ := by
  obtain ⟨g, hg, hrep⟩ := hφ
  rw [show φ = fun z ↦ ∫ w, g w * ψ (w * z) ∂μL from funext hrep]
  exact continuous_of_dominated (bound := fun w ↦ ‖g w‖)
    (fun z ↦ (integrable_mul_addChar hψ_cont hψ_unit hg z).aestronglyMeasurable)
    (fun _ ↦ Eventually.of_forall fun w ↦ by rw [norm_mul, hψ_unit, mul_one]) hg.norm
    (Eventually.of_forall fun _ ↦
      continuous_const.mul (hψ_cont.comp (continuous_const.mul continuous_id)))
lemma IsInWienerAlgebra.zero (ψ : AddChar L ℂ) (μL : Measure L) : IsInWienerAlgebra ψ μL 0 :=
  ⟨0, integrable_zero L ℂ μL, fun z ↦ by simp [localIFT]⟩
lemma IsInWienerAlgebra.add [BorelSpace L] {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ)
    (hψ_unit : ∀ x : L, ‖ψ x‖ = 1) {μL : Measure L} {φ₁ φ₂ : L → ℂ}
    (h₁ : IsInWienerAlgebra ψ μL φ₁) (h₂ : IsInWienerAlgebra ψ μL φ₂) :
    IsInWienerAlgebra ψ μL (φ₁ + φ₂) := by
  obtain ⟨g₁, hg₁, hrep₁⟩ := h₁; obtain ⟨g₂, hg₂, hrep₂⟩ := h₂
  refine ⟨g₁ + g₂, hg₁.add hg₂, fun z ↦ ?_⟩
  simp only [Pi.add_apply, localIFT, add_mul, hrep₁ z, hrep₂ z]
  exact (integral_add (integrable_mul_addChar hψ_cont hψ_unit hg₁ z)
    (integrable_mul_addChar hψ_cont hψ_unit hg₂ z)).symm
lemma IsInWienerAlgebra.neg {ψ : AddChar L ℂ} {μL : Measure L} {φ : L → ℂ}
    (hφ : IsInWienerAlgebra ψ μL φ) : IsInWienerAlgebra ψ μL (-φ) := by
  obtain ⟨g, hg, hrep⟩ := hφ
  exact ⟨-g, hg.neg, fun z ↦ by simp [localIFT, hrep z, integral_neg]⟩
lemma IsInWienerAlgebra.smul {ψ : AddChar L ℂ} {μL : Measure L} {φ : L → ℂ} (c : ℂ)
    (hφ : IsInWienerAlgebra ψ μL φ) : IsInWienerAlgebra ψ μL (c • φ) := by
  obtain ⟨g, hg, hrep⟩ := hφ
  refine ⟨c • g, hg.smul c, fun z ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, localIFT, hrep z, mul_assoc, integral_const_mul]
/-- Subadditivity of `wienerNorm` on `W(K_ℓ, ℂ)`. -/
theorem wienerNorm_add_le [BorelSpace L] {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ)
    (hψ_unit : ∀ x : L, ‖ψ x‖ = 1) {μL : Measure L} {φ₁ φ₂ : L → ℂ}
    (h₁ : IsInWienerAlgebra ψ μL φ₁) (h₂ : IsInWienerAlgebra ψ μL φ₂) :
    wienerNorm ψ μL (φ₁ + φ₂) ≤ wienerNorm ψ μL φ₁ + wienerNorm ψ μL φ₂ := by
  obtain ⟨g₁₀, hg₁₀, hr₁₀⟩ := h₁; obtain ⟨g₂₀, hg₂₀, hr₂₀⟩ := h₂
  have hle : ∀ g₁ g₂ : L → ℂ, Integrable g₁ μL → (∀ z, φ₁ z = localIFT ψ μL g₁ z) →
      Integrable g₂ μL → (∀ z, φ₂ z = localIFT ψ μL g₂ z) →
      wienerNorm ψ μL (φ₁ + φ₂) ≤ (∫ w, ‖g₁ w‖ ∂μL) + ∫ w, ‖g₂ w‖ ∂μL := by
    intro g₁ g₂ hg₁ hr₁ hg₂ hr₂
    refine (wienerNorm_le_integral_norm (hg₁.add hg₂) fun z ↦ by
      simp only [Pi.add_apply, localIFT, add_mul, hr₁ z, hr₂ z]
      exact (integral_add (integrable_mul_addChar hψ_cont hψ_unit hg₁ z)
        (integrable_mul_addChar hψ_cont hψ_unit hg₂ z)).symm).trans ?_
    rw [← integral_add hg₁.norm hg₂.norm]
    exact integral_mono (hg₁.add hg₂).norm (hg₁.norm.add hg₂.norm) fun w ↦ norm_add_le (g₁ w) (g₂ w)
  have h1 : ∀ g₂ : L → ℂ, Integrable g₂ μL → (∀ z, φ₂ z = localIFT ψ μL g₂ z) →
      wienerNorm ψ μL (φ₁ + φ₂) - ∫ w, ‖g₂ w‖ ∂μL ≤ wienerNorm ψ μL φ₁ := fun g₂ hg₂ hr₂ ↦
    le_csInf ⟨∫ w, ‖g₁₀ w‖ ∂μL, g₁₀, hg₁₀, hr₁₀, rfl⟩ fun _ ⟨g₁, hg₁, hr₁, hr⟩ ↦ by
      rw [hr]; linarith [hle g₁ g₂ hg₁ hr₁ hg₂ hr₂]
  have h2 : wienerNorm ψ μL (φ₁ + φ₂) - wienerNorm ψ μL φ₁ ≤ wienerNorm ψ μL φ₂ :=
    le_csInf ⟨∫ w, ‖g₂₀ w‖ ∂μL, g₂₀, hg₂₀, hr₂₀, rfl⟩ fun _ ⟨g₂, hg₂, hr₂, hr⟩ ↦ by
      rw [hr]; linarith [h1 g₂ hg₂ hr₂]
  linarith
/-- Scalar homogeneity bound for `wienerNorm` on `W(K_ℓ, ℂ)`. -/
theorem wienerNorm_smul_le {ψ : AddChar L ℂ} {μL : Measure L} (c : ℂ) {φ : L → ℂ}
    (hφ : IsInWienerAlgebra ψ μL φ) :
    wienerNorm ψ μL (c • φ) ≤ ‖c‖ * wienerNorm ψ μL φ := by
  by_cases hc : c = 0
  · subst hc; simp only [zero_smul, norm_zero, zero_mul]
    exact le_of_eq (le_antisymm
      ((wienerNorm_le_integral_norm (integrable_zero L ℂ μL) (fun z ↦ by simp [localIFT])).trans_eq
        (by simp)) (wienerNorm_nonneg ψ μL 0))
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨g₀, hg₀, hr₀⟩ := hφ
    rw [← div_le_iff₀' hc_pos]
    refine le_csInf ⟨∫ w, ‖g₀ w‖ ∂μL, g₀, hg₀, hr₀, rfl⟩ fun _ ⟨g, hg, hrep, hr⟩ ↦ ?_
    rw [hr, div_le_iff₀' hc_pos]
    refine (wienerNorm_le_integral_norm (hg.smul c) fun z ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, localIFT, hrep z, mul_assoc,
        integral_const_mul]).trans_eq ?_
    simp_rw [Pi.smul_apply, norm_smul, integral_const_mul]
section ConvolutionAndMul
variable [BorelSpace L] [SecondCountableTopology L] {μL : Measure L}
variable [μL.IsAddLeftInvariant] [SFinite μL]
/-- Integrability of `localConv μL g₁ g₂` for `g₁, g₂ ∈ L¹(μL)`. -/
theorem integrable_localConv {g₁ g₂ : L → ℂ} (hg₁ : Integrable g₁ μL) (hg₂ : Integrable g₂ μL) :
    Integrable (localConv μL g₁ g₂) μL := by
  have heq : localConv μL g₁ g₂ = convolution g₁ g₂ (ContinuousLinearMap.mul ℝ ℂ) μL :=
    funext fun w ↦ by simp [localConv, convolution_def]
  rw [heq]; exact hg₁.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hg₂
/-- Young's `L¹` convolution inequality: `‖g₁ ★ g₂‖₁ ≤ ‖g₁‖₁ · ‖g₂‖₁`. -/
theorem integral_norm_localConv_le {g₁ g₂ : L → ℂ} (hg₁ : Integrable g₁ μL)
    (hg₂ : Integrable g₂ μL) :
    ∫ w, ‖localConv μL g₁ g₂ w‖ ∂μL ≤ (∫ w, ‖g₁ w‖ ∂μL) * (∫ w, ‖g₂ w‖ ∂μL) := by
  have hprod : Integrable (fun p : L × L ↦ g₁ p.2 * g₂ (p.1 - p.2)) (μL.prod μL) := by
    simpa using hg₁.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hg₂
  have hnorm : Integrable (fun p : L × L ↦ ‖g₁ p.2‖ * ‖g₂ (p.1 - p.2)‖) (μL.prod μL) := by
    simpa only [norm_mul] using hprod.norm
  have hnorm_l : Integrable (fun w ↦ ∫ t, ‖g₁ t‖ * ‖g₂ (w - t)‖ ∂μL) μL := hnorm.integral_prod_left
  calc ∫ w, ‖localConv μL g₁ g₂ w‖ ∂μL
      ≤ ∫ w, ∫ t, ‖g₁ t‖ * ‖g₂ (w - t)‖ ∂μL ∂μL := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_l
          (Eventually.of_forall fun w ↦ ?_)
        simpa only [localConv, norm_mul] using
          norm_integral_le_integral_norm (fun t ↦ g₁ t * g₂ (w - t))
    _ = ∫ t, ∫ w, ‖g₁ t‖ * ‖g₂ (w - t)‖ ∂μL ∂μL := integral_integral_swap hnorm
    _ = ∫ t, ‖g₁ t‖ * ∫ w, ‖g₂ w‖ ∂μL ∂μL := by
        congr 1; funext t; rw [integral_const_mul, integral_sub_right_eq_self (fun w ↦ ‖g₂ w‖) t]
    _ = (∫ t, ‖g₁ t‖ ∂μL) * (∫ w, ‖g₂ w‖ ∂μL) := integral_mul_const _ _
/-- Convolution theorem: the inverse Fourier transform maps convolution to pointwise product. -/
theorem localIFT_localConv {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ)
    (hψ_unit : ∀ x : L, ‖ψ x‖ = 1) {g₁ g₂ : L → ℂ} (hg₁ : Integrable g₁ μL)
    (hg₂ : Integrable g₂ μL) (z : L) :
    localIFT ψ μL (localConv μL g₁ g₂) z = localIFT ψ μL g₁ z * localIFT ψ μL g₂ z := by
  have hprod : Integrable (fun p : L × L ↦ g₁ p.2 * g₂ (p.1 - p.2)) (μL.prod μL) := by
    simpa using hg₁.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hg₂
  have hψm : AEStronglyMeasurable (fun p : L × L ↦ ψ (p.1 * z)) (μL.prod μL) :=
    (hψ_cont.comp (continuous_fst.mul continuous_const)).aestronglyMeasurable
  have hint : Integrable (fun p : L × L ↦ g₁ p.2 * g₂ (p.1 - p.2) * ψ (p.1 * z)) (μL.prod μL) :=
    hprod.norm.mono' (hprod.aestronglyMeasurable.mul hψm)
      (Eventually.of_forall fun p ↦ by rw [norm_mul, hψ_unit, mul_one])
  calc localIFT ψ μL (localConv μL g₁ g₂) z
      = ∫ w, ∫ t, g₁ t * g₂ (w - t) * ψ (w * z) ∂μL ∂μL := by
        unfold localIFT localConv; congr 1; funext w; exact (integral_mul_const _ _).symm
    _ = ∫ t, ∫ w, g₁ t * g₂ (w - t) * ψ (w * z) ∂μL ∂μL := integral_integral_swap hint
    _ = ∫ t, (g₁ t * ψ (t * z)) * ∫ u, g₂ u * ψ (u * z) ∂μL ∂μL := by
        congr 1; funext t
        rw [← integral_add_right_eq_self (fun w ↦ g₁ t * g₂ (w - t) * ψ (w * z)) t]
        have hrew : (fun u : L ↦ g₁ t * g₂ (u + t - t) * ψ ((u + t) * z)) =
            fun u : L ↦ (g₁ t * ψ (t * z)) * (g₂ u * ψ (u * z)) := funext fun u ↦ by
          rw [add_sub_cancel_right, add_mul, AddChar.map_add_eq_mul]; ring
        rw [hrew, integral_const_mul]
    _ = localIFT ψ μL g₁ z * localIFT ψ μL g₂ z := by unfold localIFT; exact integral_mul_const _ _
/-- Banach-algebra closure of `W(K_ℓ, ℂ)` under pointwise multiplication (Defn L1943–1946). -/
theorem IsInWienerAlgebra.mul {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ)
    (hψ_unit : ∀ x : L, ‖ψ x‖ = 1) {φ₁ φ₂ : L → ℂ}
    (h₁ : IsInWienerAlgebra ψ μL φ₁) (h₂ : IsInWienerAlgebra ψ μL φ₂) :
    IsInWienerAlgebra ψ μL (φ₁ * φ₂) := by
  obtain ⟨g₁, hg₁, hr₁⟩ := h₁; obtain ⟨g₂, hg₂, hr₂⟩ := h₂
  exact ⟨localConv μL g₁ g₂, integrable_localConv hg₁ hg₂, fun z ↦ by
    simp only [Pi.mul_apply, hr₁ z, hr₂ z, localIFT_localConv hψ_cont hψ_unit hg₁ hg₂ z]⟩
/-- Submultiplicativity of the Wiener norm: `‖φ₁ · φ₂‖_W ≤ ‖φ₁‖_W · ‖φ₂‖_W` (L1943–1946). -/
theorem wienerNorm_mul_le {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ)
    (hψ_unit : ∀ x : L, ‖ψ x‖ = 1) {φ₁ φ₂ : L → ℂ}
    (h₁ : IsInWienerAlgebra ψ μL φ₁) (h₂ : IsInWienerAlgebra ψ μL φ₂) :
    wienerNorm ψ μL (φ₁ * φ₂) ≤ wienerNorm ψ μL φ₁ * wienerNorm ψ μL φ₂ := by
  obtain ⟨g₁₀, hg₁₀, hr₁₀⟩ := h₁; obtain ⟨g₂₀, hg₂₀, hr₂₀⟩ := h₂
  have hprod_le : ∀ g₁ g₂ : L → ℂ, Integrable g₁ μL → (∀ z, φ₁ z = localIFT ψ μL g₁ z) →
      Integrable g₂ μL → (∀ z, φ₂ z = localIFT ψ μL g₂ z) →
      wienerNorm ψ μL (φ₁ * φ₂) ≤ (∫ w, ‖g₁ w‖ ∂μL) * (∫ w, ‖g₂ w‖ ∂μL) :=
    fun g₁ g₂ hg₁ hr₁ hg₂ hr₂ ↦
      (wienerNorm_le_integral_norm (integrable_localConv hg₁ hg₂) fun z ↦ by
        simp only [Pi.mul_apply, hr₁ z, hr₂ z, localIFT_localConv hψ_cont hψ_unit hg₁ hg₂ z]).trans
        (integral_norm_localConv_le hg₁ hg₂)
  by_cases hw₁ : wienerNorm ψ μL φ₁ = 0
  · rw [hw₁, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ by
      rw [zero_add]; set B : ℝ := ∫ w, ‖g₂₀ w‖ ∂μL + 1
      have hB : 0 < B := lt_of_le_of_lt (integral_nonneg fun _ ↦ norm_nonneg _) (by linarith)
      obtain ⟨_, ⟨g₁, hg₁, hr₁, rfl⟩, hr₁_lt⟩ := (csInf_lt_iff (wienerNormSet_bddBelow ψ μL φ₁)
        ⟨∫ w, ‖g₁₀ w‖ ∂μL, g₁₀, hg₁₀, hr₁₀, rfl⟩).mp (by
          change wienerNorm ψ μL φ₁ < ε / B; rw [hw₁]; exact div_pos hε hB)
      calc wienerNorm ψ μL (φ₁ * φ₂) ≤ (∫ w, ‖g₁ w‖ ∂μL) * (∫ w, ‖g₂₀ w‖ ∂μL) :=
            hprod_le g₁ g₂₀ hg₁ hr₁ hg₂₀ hr₂₀
        _ ≤ (ε / B) * B := mul_le_mul hr₁_lt.le (by linarith)
            (integral_nonneg fun _ ↦ norm_nonneg _) (div_pos hε hB).le
        _ = ε := div_mul_cancel₀ ε hB.ne'
  · have hw₁_pos : 0 < wienerNorm ψ μL φ₁ :=
      lt_of_le_of_ne (wienerNorm_nonneg ψ μL φ₁) (Ne.symm hw₁)
    have hstep1 : ∀ g₂ : L → ℂ, Integrable g₂ μL → (∀ z, φ₂ z = localIFT ψ μL g₂ z) →
        wienerNorm ψ μL (φ₁ * φ₂) ≤ wienerNorm ψ μL φ₁ * (∫ w, ‖g₂ w‖ ∂μL) := fun g₂ hg₂ hr₂ ↦ by
      by_cases hI₂ : ∫ w, ‖g₂ w‖ ∂μL = 0
      · have h0 := hprod_le g₁₀ g₂ hg₁₀ hr₁₀ hg₂ hr₂; rw [hI₂, mul_zero] at h0 ⊢; exact h0
      · have hI₂_pos : 0 < ∫ w, ‖g₂ w‖ ∂μL :=
          lt_of_le_of_ne (integral_nonneg fun _ ↦ norm_nonneg _) (Ne.symm hI₂)
        rw [← div_le_iff₀ hI₂_pos]
        exact le_csInf ⟨∫ w, ‖g₁₀ w‖ ∂μL, g₁₀, hg₁₀, hr₁₀, rfl⟩ fun _ ⟨g₁, hg₁, hr₁, hr⟩ ↦
          hr ▸ (div_le_iff₀ hI₂_pos).mpr (hprod_le g₁ g₂ hg₁ hr₁ hg₂ hr₂)
    rw [← div_le_iff₀' hw₁_pos]
    exact le_csInf ⟨∫ w, ‖g₂₀ w‖ ∂μL, g₂₀, hg₂₀, hr₂₀, rfl⟩ fun _ ⟨g₂, hg₂, hr₂, hr⟩ ↦
      hr ▸ (div_le_iff₀' hw₁_pos).mpr (hstep1 g₂ hg₂ hr₂)
end ConvolutionAndMul
end WienerAlgebra

/-! ### 2. Wiener Linear Functional, Self-Similar Measure `μ_{H,ℓ}`, and Uniqueness -/
section SelfSimilarMeasureSection
variable {L : Type*} [NormedField L] [MeasurableSpace L]
/-- The Wiener linear functional `g ↦ ∫ t, g t * charFunc ψ X hp (-t) ∂μL` (eq. 1962). -/
noncomputable def wienerFunctional {p : ℕ} (ψ : AddChar L ℂ) (μL : Measure L)
    (X : PAdicBase p → L) (hp : 2 ≤ p) (g : L → ℂ) : ℂ :=
  ∫ t, g t * charFunc ψ X hp (-t) ∂μL
private lemma integrable_wienerFubini [BorelSpace L] [SecondCountableTopology L] {p : ℕ}
    (hp : 2 ≤ p) {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ) (hψ_unit : ∀ x : L, ‖ψ x‖ = 1)
    {μL : Measure L} {X : PAdicBase p → L} (hX : AEMeasurable X (pAdicHaar hp))
    {g : L → ℂ} (hg : Integrable g μL) :
    Integrable (Function.uncurry fun t (z : PAdicBase p) ↦ g t * ψ (t * X z))
      (μL.prod (pAdicHaar hp)) := by
  have hpair : AEMeasurable (fun q : L × PAdicBase p ↦ (q.1, X q.2)) (μL.prod (pAdicHaar hp)) :=
    measurable_fst.aemeasurable.prodMk hX.comp_snd
  have hψm : AEStronglyMeasurable (fun q : L × PAdicBase p ↦ ψ (q.1 * X q.2))
      (μL.prod (pAdicHaar hp)) :=
    ((hψ_cont.comp continuous_mul).measurable.comp_aemeasurable hpair).aestronglyMeasurable
  exact (hg.norm.mul_prod (integrable_const (1 : ℝ))).mono'
    (hg.aestronglyMeasurable.comp_fst.mul hψm) (Eventually.of_forall fun q ↦ by
      dsimp only [Function.uncurry]; rw [norm_mul, hψ_unit, mul_one])
/-- Parseval / Fubini identity (L1995–2003): for `φ = localIFT ψ μL g` with `g ∈ L¹(μL)`,
`wienerFunctional ψ μL X hp g = ∫ z, φ (X z) ∂(pAdicHaar hp)`. -/
theorem wienerFunctional_eq_integral_pushforward [BorelSpace L] [SecondCountableTopology L] {p : ℕ}
    (hp : 2 ≤ p) {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ) (hψ_unit : ∀ x : L, ‖ψ x‖ = 1)
    {μL : Measure L} [SFinite μL] {X : PAdicBase p → L} (hX : AEMeasurable X (pAdicHaar hp))
    {g : L → ℂ} (hg : Integrable g μL) :
    wienerFunctional ψ μL X hp g = ∫ z, localIFT ψ μL g (X z) ∂(pAdicHaar hp) := by
  have hswap := integral_integral_swap (integrable_wienerFubini hp hψ_cont hψ_unit hX hg)
  have hlhs : wienerFunctional ψ μL X hp g = ∫ t, ∫ z, g t * ψ (t * X z) ∂(pAdicHaar hp) ∂μL := by
    change ∫ t, g t * (∫ z, ψ (-((-t) * X z)) ∂(pAdicHaar hp)) ∂μL = _
    congr 1; funext t; rw [← integral_const_mul]; congr 1; funext z; simp [neg_mul]
  exact hlhs.trans hswap
/-- Positivity of the Wiener linear functional on real-valued nonnegative `φ ∈ W(K_ℓ, ℂ)`
(L2007–2010). -/
theorem wienerFunctional_nonneg [BorelSpace L] [SecondCountableTopology L] {p : ℕ}
    (hp : 2 ≤ p) {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ) (hψ_unit : ∀ x : L, ‖ψ x‖ = 1)
    {μL : Measure L} [SFinite μL] {X : PAdicBase p → L} (hX : AEMeasurable X (pAdicHaar hp))
    {φ g : L → ℂ} (hg : Integrable g μL) (hφ : ∀ z : L, φ z = localIFT ψ μL g z)
    (hre : ∀ z : L, 0 ≤ (φ z).re) (him : ∀ z : L, (φ z).im = 0) :
    0 ≤ (wienerFunctional ψ μL X hp g).re ∧ (wienerFunctional ψ μL X hp g).im = 0 := by
  rw [wienerFunctional_eq_integral_pushforward hp hψ_cont hψ_unit hX hg]
  simp_rw [← hφ]
  have hcont : Continuous φ := IsInWienerAlgebra.continuous hψ_cont hψ_unit ⟨g, hg, hφ⟩
  have hint : Integrable (fun z ↦ φ (X z)) (pAdicHaar hp) :=
    Integrable.of_bound (hcont.measurable.comp_aemeasurable hX).aestronglyMeasurable
      (∫ w, ‖g w‖ ∂μL) (Eventually.of_forall fun z ↦ by
        rw [hφ]; exact norm_localIFT_le_integral_norm hψ_unit μL g (X z))
  refine ⟨?_, ?_⟩
  · rw [show (∫ z, φ (X z) ∂(pAdicHaar hp)).re =
        ∫ z, (φ (X z)).re ∂(pAdicHaar hp) from (Complex.reCLM.integral_comp_comm hint).symm]
    exact integral_nonneg fun z ↦ hre (X z)
  · rw [show (∫ z, φ (X z) ∂(pAdicHaar hp)).im =
        ∫ z, (φ (X z)).im ∂(pAdicHaar hp) from (Complex.imCLM.integral_comp_comm hint).symm]
    simp_rw [him]; exact integral_zero (PAdicBase p) ℝ
variable {F : Type*} [Field F] {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] [Algebra F K]
variable {Λ : Ideal R} {p : ℕ}
/-- Direct self-similarity on `W(K_ℓ, ℂ)` following L1984–1991 via `charFunc_functionalEq`
and Fubini's theorem. -/
theorem wienerFunctional_selfSimilar [CompleteSpace L] [BorelSpace L] [SecondCountableTopology L]
    (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (hP : H.IsProper) (hSc : H.IsScalarHydra)
    (ι : K →+* L) (hrho : contractionProd (scalarNormR H β hSc ι) < 1)
    {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ) (hψ_unit : ∀ x : L, ‖ψ x‖ = 1)
    {μL : Measure L} [SFinite μL] {φ g : L → ℂ} (hg : Integrable g μL)
    (hφ : ∀ z : L, φ z = localIFT ψ μL g z) :
    wienerFunctional ψ μL (numenExt H β hP ι) β.two_le g =
      ((p : ℂ)⁻¹) * ∑ j : Fin p,
        ∫ z, φ (ι (scalarCoeff H β hSc j : K) * numenExt H β hP ι z +
          ι (H.branchFin β j).shift) ∂(pAdicHaar β.two_le) := by
  let X := numenExt H β hP ι
  have hX : AEMeasurable X (pAdicHaar β.two_le) := aemeasurable_numenExt H β hP ι
  have hfeq : ∀ t : L, g t * charFunc ψ X β.two_le (-t) =
      ((p : ℂ)⁻¹) * ∑ j : Fin p, g t * (ψ (t * ι (H.branchFin β j).shift) *
        charFunc ψ X β.two_le (-(ι (scalarCoeff H β hSc j : K) * t))) := fun t ↦ by
    rw [charFunc_functionalEq H β hP hSc ι hrho hψ_cont hψ_unit (-t),
      ← mul_assoc, mul_comm (g t), mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show -(ι (H.branchFin β j).shift * -t) = t * ι (H.branchFin β j).shift by ring,
      show ι (scalarCoeff H β hSc j : K) * -t = -(ι (scalarCoeff H β hSc j : K) * t) by ring]
  have hterm_int : ∀ j : Fin p, Integrable (fun t ↦ g t * (ψ (t * ι (H.branchFin β j).shift) *
      charFunc ψ X β.two_le (-(ι (scalarCoeff H β hSc j : K) * t)))) μL := fun j ↦ by
    have hmeas : AEStronglyMeasurable (fun t ↦ ψ (t * ι (H.branchFin β j).shift) *
        charFunc ψ X β.two_le (-(ι (scalarCoeff H β hSc j : K) * t))) μL :=
      ((hψ_cont.comp (continuous_id.mul continuous_const)).mul
        ((continuous_charFunc β.two_le hψ_cont hψ_unit hX).comp
          (continuous_const.mul continuous_id).neg)).aestronglyMeasurable
    refine hg.norm.mono' (hg.aestronglyMeasurable.mul hmeas) (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, norm_mul, hψ_unit, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFunc_le_one β.two_le hψ_unit X _)
  change ∫ t, g t * charFunc ψ X β.two_le (-t) ∂μL = _
  simp_rw [hfeq]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hterm_int j]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  let Y : PAdicBase p → L := fun z ↦
    ι (scalarCoeff H β hSc j : K) * X z + ι (H.branchFin β j).shift
  have hY : AEMeasurable Y (pAdicHaar β.two_le) :=
    ((continuous_const.mul continuous_id).add continuous_const).measurable.comp_aemeasurable hX
  have hswap := integral_integral_swap (integrable_wienerFubini β.two_le hψ_cont hψ_unit hY hg)
  have hterm : ∫ t, g t * (ψ (t * ι (H.branchFin β j).shift) *
        charFunc ψ X β.two_le (-(ι (scalarCoeff H β hSc j : K) * t))) ∂μL =
      ∫ t, ∫ z, g t * ψ (t * Y z) ∂(pAdicHaar β.two_le) ∂μL := by
    congr 1; funext t
    change g t * (ψ (t * ι (H.branchFin β j).shift) *
        ∫ z, ψ (-(-(ι (scalarCoeff H β hSc j : K) * t) * X z)) ∂(pAdicHaar β.two_le)) = _
    rw [← integral_const_mul, ← integral_const_mul]; congr 1; funext z
    rw [show -(-(ι (scalarCoeff H β hSc j : K) * t) * X z) =
        t * (ι (scalarCoeff H β hSc j : K) * X z) by ring,
      ← mul_assoc, mul_assoc (g t), ← AddChar.map_add_eq_mul,
      show t * ι (H.branchFin β j).shift + t * (ι (scalarCoeff H β hSc j : K) * X z) =
        t * Y z by dsimp only [Y]; ring]
  rw [hterm, hswap]; congr 1; funext z; exact (hφ (Y z)).symm
/-- The self-similar Borel probability measure `μ_{H,ℓ} = (X_H)_*(pAdicHaar)` on `L`
(Proposition `prop:self-similarity of d mu_H`). -/
noncomputable def selfSimilarMeasure (H : HydraMap F R K Λ) (β : CosetEnum R Λ p)
    (hP : H.IsProper) (ι : K →+* L) : Measure L :=
  (pAdicHaar β.two_le).map (numenExt H β hP ι)
instance instIsProbabilityMeasureSelfSimilarMeasure [CompleteSpace L] [BorelSpace L]
    (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (hP : H.IsProper) (ι : K →+* L) :
    IsProbabilityMeasure (selfSimilarMeasure H β hP ι) :=
  (Measure.isProbabilityMeasure_map_iff (aemeasurable_numenExt H β hP ι)).mpr inferInstance
/-- Fourier–Stieltjes transform of `μ_{H,ℓ}` (eq. 1966):
`∫ z, ψ (-(t * z)) ∂μ_{H,ℓ} = charFunc ψ X_H t`. -/
theorem integral_char_selfSimilarMeasure [CompleteSpace L] [BorelSpace L]
    (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (hP : H.IsProper) (ι : K →+* L)
    {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ) (t : L) :
    ∫ z, ψ (-(t * z)) ∂(selfSimilarMeasure H β hP ι) =
      charFunc ψ (numenExt H β hP ι) β.two_le t := by
  change ∫ z, ψ (-(t * z)) ∂((pAdicHaar β.two_le).map (numenExt H β hP ι)) =
    ∫ z, ψ (-(t * numenExt H β hP ι z)) ∂(pAdicHaar β.two_le)
  exact integral_map (aemeasurable_numenExt H β hP ι)
    (hψ_cont.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable
/-- Compatibility of `selfSimilarMeasure` with the Wiener functional (eq. 1962). -/
theorem integral_selfSimilarMeasure_eq_wienerFunctional [CompleteSpace L] [BorelSpace L]
    [SecondCountableTopology L] (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (hP : H.IsProper)
    (ι : K →+* L) {ψ : AddChar L ℂ} (hψ_cont : Continuous ψ) (hψ_unit : ∀ x : L, ‖ψ x‖ = 1)
    {μL : Measure L} [SFinite μL] {φ g : L → ℂ} (hg : Integrable g μL)
    (hφ : ∀ z : L, φ z = localIFT ψ μL g z) :
    ∫ z, φ z ∂(selfSimilarMeasure H β hP ι) =
      wienerFunctional ψ μL (numenExt H β hP ι) β.two_le g := by
  have hcont : Continuous φ := IsInWienerAlgebra.continuous hψ_cont hψ_unit ⟨g, hg, hφ⟩
  rw [selfSimilarMeasure, integral_map (aemeasurable_numenExt H β hP ι) hcont.aestronglyMeasurable,
    wienerFunctional_eq_integral_pushforward β.two_le hψ_cont hψ_unit
      (aemeasurable_numenExt H β hP ι) hg]
  congr 1; funext z; exact hφ _
/-- Repaired pushforward integral identity (eq. 1980): holds for every `f` that is
`AEStronglyMeasurable` (and in particular every `f ∈ L¹(L, μ_{H,ℓ})`). -/
theorem integral_selfSimilarMeasure_eq_integral_pAdicHaar [CompleteSpace L] [BorelSpace L]
    (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (hP : H.IsProper) (ι : K →+* L)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : L → E}
    (hf : AEStronglyMeasurable f (selfSimilarMeasure H β hP ι)) :
    ∫ z, f z ∂(selfSimilarMeasure H β hP ι) =
      ∫ z, f (numenExt H β hP ι z) ∂(pAdicHaar β.two_le) :=
  integral_map (aemeasurable_numenExt H β hP ι) hf
/-- Positive linear functional `f ↦ ∫ z, f (X_H z) ∂(pAdicHaar)` on `C_c(L, ℝ)` (L2010–2016). -/
noncomputable def numenPositiveLinearMap [CompleteSpace L] [BorelSpace L]
    (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (hP : H.IsProper) (ι : K →+* L) :
    C_c(L, ℝ) →ₚ[ℝ] ℝ :=
  CompactlySupportedContinuousMap.integralPositiveLinearMap (selfSimilarMeasure H β hP ι)
lemma numenPositiveLinearMap_apply [CompleteSpace L] [BorelSpace L]
    (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (hP : H.IsProper) (ι : K →+* L)
    (f : C_c(L, ℝ)) :
    numenPositiveLinearMap H β hP ι f =
      ∫ z, f (numenExt H β hP ι z) ∂(pAdicHaar β.two_le) := by
  change ∫ z, f z ∂(selfSimilarMeasure H β hP ι) = _
  exact integral_selfSimilarMeasure_eq_integral_pAdicHaar H β hP ι f.continuous.aestronglyMeasurable
/-- Riesz–Markov–Kakutani representation (L2015–2016): when `L` is locally compact and
`selfSimilarMeasure` is regular, the Riesz measure representing `numenPositiveLinearMap` equals
`selfSimilarMeasure`. -/
theorem rieszMeasure_eq_selfSimilarMeasure [CompleteSpace L] [BorelSpace L] [LocallyCompactSpace L]
    (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (hP : H.IsProper) (ι : K →+* L)
    [(selfSimilarMeasure H β hP ι).Regular] :
    RealRMK.rieszMeasure (numenPositiveLinearMap H β hP ι) = selfSimilarMeasure H β hP ι :=
  RealRMK.rieszMeasure_integralPositiveLinearMap
/-- The `j`-th affine branch map `z ↦ rExt j z + ι (c_j)` extended to `L`. -/
def branchMapL (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (ι : K →+* L)
    (rExt : Fin p → (L →+ L)) (j : Fin p) (z : L) : L :=
  rExt j z + ι (H.branchFin β j).shift
omit [MeasurableSpace L] in
lemma continuous_branchMapL {H : HydraMap F R K Λ} {β : CosetEnum R Λ p} {ι : K →+* L}
    {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖) (j : Fin p) :
    Continuous (branchMapL H β ι rExt j) :=
  (continuous_rExt hbound j).add continuous_const
/-- Iterated composition of `branchMapL` along a finite list of base-`p` digits. -/
def branchCompL (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (ι : K →+* L)
    (rExt : Fin p → (L →+ L)) : List (Fin p) → L → L
  | [] => id
  | j :: js => branchMapL H β ι rExt j ∘ branchCompL H β ι rExt js
private lemma pAdicHaar_eq_avg_map {q : ℕ} (hq : 2 ≤ q) :
    pAdicHaar hq = ((q : ENNReal)⁻¹) • ∑ j : Fin q,
      (pAdicHaar hq).map (fun z : PAdicBase q ↦ (q : PAdicBase q) * z + (j.val : PAdicBase q)) := by
  have hinv := ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top q)
  ext s hs
  rw [smul_apply, smul_eq_mul, ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  have hterm : ∀ j : Fin q,
      (pAdicHaar hq).map (fun z : PAdicBase q ↦ (q : PAdicBase q) * z + (j.val : PAdicBase q)) s =
        (q : ENNReal) * pAdicHaar hq (s ∩ cosetBall 1 j.val) := fun j ↦ by
    have h := map_mul_pow_add_pAdicHaar hq 1 j.val; simp only [pow_one] at h
    rw [h, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc, hinv, one_mul]
  have hunion : s = ⋃ j : Fin q, (s ∩ cosetBall (p := q) 1 j.val) := by
    ext z; simp only [Set.mem_iUnion, Set.mem_inter_iff, PAdicBase.mem_cosetBall_iff, pow_one]
    refine ⟨fun hz ↦ ⟨⟨apprPow 1 z, by simpa [pow_one] using PAdicBase.apprPow_lt hq 1 z⟩, hz,
      (Nat.mod_eq_of_lt (by simpa [pow_one] using PAdicBase.apprPow_lt hq 1 z)).symm⟩,
      fun ⟨_, hz, _⟩ ↦ hz⟩
  conv_lhs => rw [hunion]
  rw [measure_iUnion]
  · rw [tsum_fintype]
  · intro i j hij; refine Set.disjoint_left.mpr fun z hzi hzj ↦ hij (Fin.ext ?_)
    have hi := hzi.2; have hj := hzj.2
    simp only [PAdicBase.mem_cosetBall_iff, pow_one, Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] at hi hj
    exact hi.symm.trans hj
  · exact fun j ↦ hs.inter (PAdicBase.measurableSet_cosetBall hq 1 j.val)
/-- Self-similarity of `μ_{H,ℓ}` at the measure level (eq. 1972 of
`prop:self-similarity of d mu_H`). -/
theorem selfSimilarMeasure_eq_avg_map [CompleteSpace L] [BorelSpace L]
    (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (hP : H.IsProper) (ι : K →+* L)
    {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ} (hpos : ∀ j, 0 < normR j)
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖) (hrho : contractionProd normR < 1) :
    selfSimilarMeasure H β hP ι =
      ((p : ENNReal)⁻¹) • ∑ j : Fin p,
        (selfSimilarMeasure H β hP ι).map (branchMapL H β ι rExt j) := by
  let X := numenExt H β hP ι
  have hXm : Measurable X := measurable_numenExt H β hP ι
  have hconv := ae_numenConverges_of_contractionProd_lt_one β hP hpos hcompat hbound hrho
  ext s hs
  conv_lhs => rw [selfSimilarMeasure, Measure.map_apply hXm hs, pAdicHaar_eq_avg_map β.two_le]
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← Measure.sum_fintype,
    ← Measure.sum_fintype, Measure.sum_apply _ (hXm hs), Measure.sum_apply _ hs, tsum_fintype,
    tsum_fintype]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hφm : Measurable (fun z : PAdicBase p ↦ (p : PAdicBase p) * z + (j.val : PAdicBase p)) :=
    ((continuous_const.mul continuous_id).add continuous_const).measurable
  have hbm : Measurable (branchMapL H β ι rExt j) := (continuous_branchMapL hbound j).measurable
  rw [← Measure.map_apply hXm hs, Measure.map_map hXm hφm,
    Measure.map_congr (g := branchMapL H β ι rExt j ∘ X) (by
      filter_upwards [hconv] with z hz
      exact (numenExt_functionalEq β hP hcompat hbound hz j).2),
    ← Measure.map_map hbm hXm]; rfl
private lemma integral_eq_avg_sum_of_selfSimilar [BorelSpace L] {H : HydraMap F R K Λ}
    {β : CosetEnum R Λ p} {ι : K →+* L} {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖) {ν : Measure L}
    (hν : ν = ((p : ENNReal)⁻¹) • ∑ j : Fin p, ν.map (branchMapL H β ι rExt j))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : L → E} (hf : Integrable f ν) :
    ∫ z, f z ∂ν = ((p : ℝ)⁻¹) • ∑ j : Fin p, ∫ z, f (branchMapL H β ι rExt j z) ∂ν := by
  have hp0 : (p : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by have := β.two_le; omega)
  have hptop : (p : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hsum_eq :
      Measure.sum (fun j : Fin p ↦ ν.map (branchMapL H β ι rExt j)) = (p : ENNReal) • ν := by
    rw [Measure.sum_fintype]; conv_rhs => rw [hν]
    rw [smul_smul, ENNReal.mul_inv_cancel hp0 hptop, one_smul]
  have hf_sum : Integrable f (Measure.sum fun j : Fin p ↦ ν.map (branchMapL H β ι rExt j)) :=
    hsum_eq ▸ hf.smul_measure hptop
  conv_lhs => rw [hν, ← Measure.sum_fintype]
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_sum_measure hf_sum, tsum_fintype]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact integral_map (continuous_branchMapL hbound j).measurable.aemeasurable
    (hf_sum.mono_measure (Measure.le_sum _ j)).aestronglyMeasurable
/-- Self-similarity of `μ_{H,ℓ}` at the integral level (eq. 1976 of
`prop:self-similarity of d mu_H`). -/
theorem integral_selfSimilarMeasure_eq_avg_sum [CompleteSpace L] [BorelSpace L]
    (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (hP : H.IsProper) (ι : K →+* L)
    {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ} (hpos : ∀ j, 0 < normR j)
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖) (hrho : contractionProd normR < 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : L → E}
    (hf : Integrable f (selfSimilarMeasure H β hP ι)) :
    ∫ z, f z ∂(selfSimilarMeasure H β hP ι) =
      ((p : ℝ)⁻¹) • ∑ j : Fin p,
        ∫ z, f (branchMapL H β ι rExt j z) ∂(selfSimilarMeasure H β hP ι) :=
  integral_eq_avg_sum_of_selfSimilar hbound
    (selfSimilarMeasure_eq_avg_map H β hP ι hpos hcompat hbound hrho) hf
omit [MeasurableSpace L] in
private lemma rExtSeq_cons_apply {rExt : Fin p → (L →+ L)} (j : Fin p) (js : List (Fin p))
    (y : L) : rExtSeq rExt (j :: js) y = rExt j (rExtSeq rExt js y) := rfl
omit [MeasurableSpace L] in
private lemma branchCompL_digitWord_eq {H : HydraMap F R K Λ} (β : CosetEnum R Λ p)
    (hP : H.IsProper) {ι : K →+* L} {rExt : Fin p → (L →+ L)}
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (n : ℕ) (z : PAdicBase p) (w : L) :
    branchCompL H β ι rExt (digitWord β.two_le n z) w =
      numenApprox H β hP ι n z +
        rExtSeq rExt (digitWord β.two_le n z) (w - ι (H.properNumenNat β hP 0)) := by
  induction n generalizing z with
  | zero =>
    change branchCompL H β ι rExt [] w =
      ι (H.properNumenNat β hP (apprPow 0 z)) +
        AddMonoidHom.id L (w - ι (H.properNumenNat β hP 0))
    simp [branchCompL, PAdicBase.apprPow_zero β.two_le]
  | succ k ih =>
    have hstep : numenApprox H β hP ι (k + 1) z =
        branchMapL H β ι rExt (digit β.two_le 0 z) (numenApprox H β hP ι k (shift β.two_le z)) := by
      have hap : apprPow (k + 1) z =
          p * apprPow k (shift β.two_le z) + (digit β.two_le 0 z).val := by
        have h := PAdicBase.apprPow_mul_p_add β.two_le (shift β.two_le z) (digit β.two_le 0 z) k
        rwa [PAdicBase.mul_p_add_digit_zero β.two_le z] at h
      change ι (H.properNumenNat β hP (apprPow (k + 1) z)) =
        rExt (digit β.two_le 0 z) (ι (H.properNumenNat β hP (apprPow k (shift β.two_le z)))) +
          ι (H.branchFin β (digit β.two_le 0 z)).shift
      rw [hap, H.properNumenNat_mul_add β hP, AffMap.eval_def, map_add, hcompat]
    rw [digitWord_succ_cons, branchCompL, Function.comp_apply, ih (shift β.two_le z),
      branchMapL, map_add, rExtSeq_cons_apply, hstep, branchMapL]
    ring
omit [MeasurableSpace L] in
private lemma norm_rExtSeq_digitWord_le {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖) {hp : 2 ≤ p}
    (n : ℕ) (z : PAdicBase p) (y : L) :
    ‖rExtSeq rExt (digitWord hp n z) y‖ ≤ (∏ k ∈ Finset.range n, normR (digit hp k z)) * ‖y‖ := by
  induction n generalizing z with
  | zero => change ‖AddMonoidHom.id L y‖ ≤ (∏ k ∈ Finset.range 0, _) * ‖y‖; simp
  | succ k ih =>
    rw [digitWord_succ_cons, rExtSeq_cons_apply, Finset.prod_range_succ',
      mul_comm (∏ _ ∈ Finset.range k, _), mul_assoc]
    refine (hbound _ _).trans (mul_le_mul_of_nonneg_left ?_ (normR_nonneg_of_bound hbound _))
    simpa only [PAdicBase.digit_shift] using ih (shift hp z)
omit [MeasurableSpace L] in
private lemma continuous_branchCompL {H : HydraMap F R K Λ} {β : CosetEnum R Λ p} {ι : K →+* L}
    {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ}
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖) (js : List (Fin p)) :
    Continuous (branchCompL H β ι rExt js) := by
  induction js with
  | nil => exact continuous_id
  | cons d ds ih => exact (continuous_branchMapL hbound d).comp ih
private lemma digitWord_eq_of_apprPow_eq {q : ℕ} (hq : 2 ≤ q) {n : ℕ} {x y : PAdicBase q}
    (hxy : apprPow n x = apprPow n y) : digitWord hq n x = digitWord hq n y := by
  change (List.range n).map (fun k ↦ digit hq k x) = (List.range n).map (fun k ↦ digit hq k y)
  refine List.map_congr_left fun k hk ↦ ?_
  rw [List.mem_range] at hk; apply Fin.ext
  change apprPow (k + 1) x / q ^ k = apprPow (k + 1) y / q ^ k
  rw [← PAdicBase.apprPow_mod_eq hq hk x, ← PAdicBase.apprPow_mod_eq hq hk y, hxy]
/-- Uniqueness of the self-similar Borel probability measure (L1969 & L2017 of
`prop:self-similarity of d mu_H`): on any complete normed field `L` (archimedean or
non-archimedean), `selfSimilarMeasure H β hP ι` is the unique Borel probability measure satisfying
`ν = p⁻¹ • ∑ j, ν.map (branchMapL j)`. -/
theorem eq_selfSimilarMeasure_of_selfSimilar [CompleteSpace L] [BorelSpace L]
    (H : HydraMap F R K Λ) (β : CosetEnum R Λ p) (hP : H.IsProper) (ι : K →+* L)
    {rExt : Fin p → (L →+ L)} {normR : Fin p → ℝ} (hpos : ∀ j, 0 < normR j)
    (hcompat : ∀ j (x : K), rExt j (ι x) = ι ((H.branchFin β j).linear x))
    (hbound : ∀ j (y : L), ‖rExt j y‖ ≤ normR j * ‖y‖) (hrho : contractionProd normR < 1)
    {ν : Measure L} [IsProbabilityMeasure ν]
    (hν : ν = ((p : ENNReal)⁻¹) • ∑ j : Fin p, ν.map (branchMapL H β ι rExt j)) :
    ν = selfSimilarMeasure H β hP ι := by
  have : CompactSpace (PAdicBase p) := PAdicBase.compactSpace_of_two_le β.two_le
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f : L →ᵇ ℝ ↦ ?_
  have hiter : ∀ (n : ℕ) (g : L →ᵇ ℝ), ∫ w, g w ∂ν =
      ∫ z, (∫ w, g (branchCompL H β ι rExt (digitWord β.two_le n z) w) ∂ν)
        ∂(pAdicHaar β.two_le) := by
    intro n; induction n with
    | zero =>
      intro g
      change ∫ w, g w ∂ν = ∫ _z, (∫ w, g (branchCompL H β ι rExt [] w) ∂ν) ∂(pAdicHaar β.two_le)
      simp [branchCompL]
    | succ k ih =>
      intro g
      let Fk : PAdicBase p → ℝ := fun z ↦
        ∫ w, g (branchCompL H β ι rExt (digitWord β.two_le (k + 1) z) w) ∂ν
      have hFk_int : Integrable Fk (pAdicHaar β.two_le) :=
        ((show IsLocallyConstantMod (k + 1) Fk from fun x y hxy ↦ by
          simp only [Fk, digitWord_eq_of_apprPow_eq β.two_le hxy]).continuous
          β.two_le).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_eq_avg_sum_of_selfSimilar hbound hν (g.integrable ν),
        integral_pAdicHaar_eq_avg_sum_fin β.two_le hFk_int]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      let gj : L →ᵇ ℝ := g.compContinuous ⟨branchMapL H β ι rExt j, continuous_branchMapL hbound j⟩
      rw [show (∫ w, g (branchMapL H β ι rExt j w) ∂ν) = ∫ w, gj w ∂ν from rfl, ih gj]
      congr 1; funext z
      simp only [Fk, gj, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
        digitWord_succ_cons, PAdicBase.digit_mul_p_add_zero, PAdicBase.shift_mul_p_add,
        branchCompL, Function.comp_apply]
  let F : ℕ → PAdicBase p → ℝ := fun n z ↦
    ∫ w, f (branchCompL H β ι rExt (digitWord β.two_le n z) w) ∂ν
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (pAdicHaar β.two_le) := fun n ↦
    ((show IsLocallyConstantMod n (F n) from fun x y hxy ↦ by
      simp only [F, digitWord_eq_of_apprPow_eq β.two_le hxy]).continuous
      β.two_le).aestronglyMeasurable
  have hF_bound : ∀ n, ∀ᵐ z ∂(pAdicHaar β.two_le), ‖F n z‖ ≤ ‖f‖ := fun n ↦
    Eventually.of_forall fun z ↦ by
      simpa [F, Measure.real_def] using norm_integral_le_of_norm_le_const (μ := ν) (C := ‖f‖)
        (Eventually.of_forall fun w ↦ f.norm_coe_le_norm _)
  have hF_lim : ∀ᵐ z ∂(pAdicHaar β.two_le),
      Tendsto (fun n ↦ F n z) atTop (nhds (f (numenExt H β hP ι z))) := by
    filter_upwards [ae_numenConverges_of_contractionProd_lt_one β hP hpos hcompat hbound hrho,
      ae_tendsto_prod_normR_zero_of_contractionProd_lt_one β.two_le hpos hrho] with z hconv hprod
    rw [show f (numenExt H β hP ι z) = ∫ _w, f (numenExt H β hP ι z) ∂ν by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ (f.continuous.comp (continuous_branchCompL hbound _)).aestronglyMeasurable)
      (integrable_const ‖f‖) (fun _ ↦ Eventually.of_forall fun w ↦ f.norm_coe_le_norm _)
      (Eventually.of_forall fun w ↦ (f.continuous.tendsto _).comp ?_)
    have hrem : Tendsto
        (fun n ↦ rExtSeq rExt (digitWord β.two_le n z) (w - ι (H.properNumenNat β hP 0)))
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ norm_rExtSeq_digitWord_le hbound n z _)
        (by simpa using hprod.mul_const ‖w - ι (H.properNumenNat β hP 0)‖)
    simp_rw [branchCompL_digitWord_eq β hP hcompat]
    simpa only [add_zero] using (tendsto_numenApprox_numenExt hconv).add hrem
  have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖) hF_meas
    (integrable_const ‖f‖) hF_bound hF_lim
  have hconst_seq : Tendsto (fun n ↦ ∫ z, F n z ∂(pAdicHaar β.two_le)) atTop
      (nhds (∫ w, f w ∂ν)) := by
    simp_rw [show ∀ n, ∫ z, F n z ∂(pAdicHaar β.two_le) = ∫ w, f w ∂ν from fun n ↦ (hiter n f).symm]
    exact tendsto_const_nhds
  rw [tendsto_nhds_unique hconst_seq htend,
    integral_selfSimilarMeasure_eq_integral_pAdicHaar H β hP ι f.continuous.aestronglyMeasurable]
end SelfSimilarMeasureSection

/-! ### 3. Counterexample: Haar-`L¹` Domain of Eq. (1980) -/
section HaarL1Counterexample
private lemma twoIdeal_eq_span : HydraMap.twoIdeal = Ideal.span {(2 : ℤ)} := rfl
/-- Concrete proper, centered, scalar `2ℤ`-Hydra map on `ℚ` with branches `H_0(z) = (1/2) z` and
`H_1(z) = z`, whose numen is identically `0` and whose real self-similar measure is `δ_0`. -/
noncomputable def zeroNumenHydra : HydraMap ℚ ℤ ℚ HydraMap.twoIdeal where
  ideal_ne_bot := HydraMap.twoIdeal_ne_bot
  ideal_ne_top := HydraMap.twoIdeal_ne_top
  branch j := by
    classical
    exact if j = 0 then AffMap.ofScalar (Units.mk0 (1 / 2 : ℚ) (by norm_num)) 0
      else AffMap.ofScalar (1 : ℚˣ) 0
  maps_coset j z hz := by
    classical
    rcases HydraMap.quotTwo_eq_zero_or_one j with rfl | rfl
    · have hmem : z ∈ HydraMap.twoIdeal := (Ideal.Quotient.eq_zero_iff_mem).mp hz
      rw [twoIdeal_eq_span, Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      simp only [↓reduceIte, AffMap.ofScalar_apply, Units.val_mk0, add_zero, eq_intCast]
      push_cast; ring
    · exact ⟨z, by simp [HydraMap.quotTwo_one_ne_zero]⟩
lemma zeroNumenHydra_isProper : zeroNumenHydra.IsProper := by
  rw [HydraMap.isProper_def]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨2 * y, ?_⟩⟩
  · simp only [HydraMap.oneSubZeroLinear_apply, zeroNumenHydra, ↓reduceIte,
      AffMap.ofScalar_linear_apply, Units.val_mk0] at hxy; linarith
  · simp only [HydraMap.oneSubZeroLinear_apply, zeroNumenHydra, ↓reduceIte,
      AffMap.ofScalar_linear_apply, Units.val_mk0]; ring
lemma zeroNumenHydra_isCentered : zeroNumenHydra.IsCentered := by
  rw [HydraMap.isCentered_iff_shift_eq_zero]; simp [zeroNumenHydra]
lemma zeroNumenHydra_isScalar : zeroNumenHydra.IsScalarHydra := fun j ↦ by
  rcases HydraMap.quotTwo_eq_zero_or_one j with rfl | rfl
  · exact ⟨Units.mk0 (1 / 2 : ℚ) (by norm_num), fun _ ↦ by simp [zeroNumenHydra]⟩
  · exact ⟨1, fun _ ↦ by simp [zeroNumenHydra, HydraMap.quotTwo_one_ne_zero]⟩
private lemma zeroNumenHydra_shift_eq_zero (j : Fin 2) :
    (zeroNumenHydra.branchFin HydraMap.twoCosetEnum j).shift = 0 := by
  change (zeroNumenHydra.branch (HydraMap.twoCosetEnum.equiv.symm j)).shift = 0
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
  · rw [HydraMap.twoCosetEnum_symm_zero]; simp [zeroNumenHydra]
  · rw [HydraMap.twoCosetEnum_symm_one]; simp [zeroNumenHydra, HydraMap.quotTwo_one_ne_zero]
/-- The real numen extension of `zeroNumenHydra` is identically `0`. -/
theorem numenExt_zeroNumenHydra (z : PAdicBase 2) :
    numenExt zeroNumenHydra HydraMap.twoCosetEnum zeroNumenHydra_isProper
      (Rat.castHom ℝ) z = 0 := by
  have happrox : ∀ n : ℕ, numenApprox zeroNumenHydra HydraMap.twoCosetEnum zeroNumenHydra_isProper
      (Rat.castHom ℝ) n z = 0 := fun n ↦ by
    change (Rat.castHom ℝ) (zeroNumenHydra.properNumenNat HydraMap.twoCosetEnum
      zeroNumenHydra_isProper (apprPow n z)) = 0
    rw [numenApprox_eq_sum_of_isCentered HydraMap.twoCosetEnum
      zeroNumenHydra_isProper zeroNumenHydra_isCentered]
    simp [zeroNumenHydra_shift_eq_zero]
  exact numenExt_eq_of_tendsto (by simp_rw [happrox]; exact tendsto_const_nhds)
/-- The real self-similar measure of `zeroNumenHydra` is the Dirac point mass `δ_0`. -/
theorem selfSimilarMeasure_zeroNumenHydra :
    selfSimilarMeasure zeroNumenHydra HydraMap.twoCosetEnum zeroNumenHydra_isProper
      (Rat.castHom ℝ) = Measure.dirac 0 := by
  rw [selfSimilarMeasure, show numenExt zeroNumenHydra HydraMap.twoCosetEnum
      zeroNumenHydra_isProper (Rat.castHom ℝ) = fun _ ↦ (0 : ℝ) from
      funext numenExt_zeroNumenHydra, Measure.map_const, measure_univ, one_smul]
/-- Counterexample: for the proper, centered, scalar `2ℤ`-Hydra map `zeroNumenHydra` on `ℝ`
(`ρ_{H,∞} = 1/2 < 1`, `μ_{H,∞} = δ_0`), the indicator `f = 1_{0}` and `g = 0` are both
Lebesgue-integrable and equal Lebesgue-a.e. (hence represent the same element of `L¹(ℝ, volume)`),
yet `∫ z, f z ∂μ_{H,∞} = 1 ≠ 0 = ∫ z, g z ∂μ_{H,∞}`, showing that eq. (1980) (`v4`) is not
well-defined on Haar-`L¹` equivalence classes and requires `L¹(K_ℓ, μ_{H,ℓ})`. -/
theorem pushforward_integral_L1_haar_counterexample :
    let ι := Rat.castHom ℝ
    let μH := selfSimilarMeasure zeroNumenHydra HydraMap.twoCosetEnum zeroNumenHydra_isProper ι
    let normR := scalarNormR zeroNumenHydra HydraMap.twoCosetEnum zeroNumenHydra_isScalar ι
    let f : ℝ → ℂ := Set.indicator ({0} : Set ℝ) 1
    let g : ℝ → ℂ := 0
    zeroNumenHydra.IsProper ∧ zeroNumenHydra.IsCentered ∧ zeroNumenHydra.IsScalarHydra ∧
      contractionProd normR < 1 ∧
      μH = Measure.dirac 0 ∧
      Integrable f volume ∧ Integrable g volume ∧ f =ᵐ[volume] g ∧
      (∫ z, f z ∂μH) ≠ (∫ z, g z ∂μH) := by
  intro ι μH normR f g
  have hr0 : normR 0 = 1 / 2 := by
    have hs := scalarCoeff_spec zeroNumenHydra HydraMap.twoCosetEnum zeroNumenHydra_isScalar 0 1
    have hlin : (zeroNumenHydra.branchFin HydraMap.twoCosetEnum 0).linear 1 = 1 / 2 := by
      change (zeroNumenHydra.branch (HydraMap.twoCosetEnum.equiv.symm 0)).linear 1 = 1 / 2
      rw [HydraMap.twoCosetEnum_symm_zero]; simp [zeroNumenHydra]
    have hq : (scalarCoeff zeroNumenHydra HydraMap.twoCosetEnum zeroNumenHydra_isScalar 0 : ℚ) =
        1 / 2 := by linarith
    change ‖ι (scalarCoeff zeroNumenHydra HydraMap.twoCosetEnum zeroNumenHydra_isScalar 0 : ℚ)‖ = _
    rw [hq]; norm_num [ι]
  have hr1 : normR 1 = 1 := by
    have hs := scalarCoeff_spec zeroNumenHydra HydraMap.twoCosetEnum zeroNumenHydra_isScalar 1 1
    have hlin : (zeroNumenHydra.branchFin HydraMap.twoCosetEnum 1).linear 1 = 1 := by
      change (zeroNumenHydra.branch (HydraMap.twoCosetEnum.equiv.symm 1)).linear 1 = 1
      rw [HydraMap.twoCosetEnum_symm_one]; simp [zeroNumenHydra, HydraMap.quotTwo_one_ne_zero]
    have hq : (scalarCoeff zeroNumenHydra HydraMap.twoCosetEnum zeroNumenHydra_isScalar 1 : ℚ) =
        1 := by linarith
    change ‖ι (scalarCoeff zeroNumenHydra HydraMap.twoCosetEnum zeroNumenHydra_isScalar 1 : ℚ)‖ = _
    rw [hq]; norm_num [ι]
  have hae : f =ᵐ[volume] g := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := ({0} : Set ℝ)) ?_ Real.volume_singleton
    intro x hx; by_contra hx0
    exact hx (by simp only [f, g, Set.indicator_of_notMem hx0, Pi.zero_apply])
  have hμH : μH = Measure.dirac 0 := selfSimilarMeasure_zeroNumenHydra
  have hgf : Integrable g volume := integrable_zero ℝ ℂ volume
  refine ⟨zeroNumenHydra_isProper, zeroNumenHydra_isCentered, zeroNumenHydra_isScalar,
    by change (∏ j : Fin 2, normR j) < 1; rw [Fin.prod_univ_two, hr0, hr1]; norm_num,
    hμH, hgf.congr hae.symm, hgf, hae, ?_⟩
  have hf_int : ∫ z, f z ∂μH = 1 := by
    rw [hμH, integral_dirac' f 0
      (measurable_const.indicator (MeasurableSet.singleton 0)).stronglyMeasurable]
    simp [f]
  have hg_int : ∫ z, g z ∂μH = 0 := by
    rw [hμH, integral_dirac' g 0 stronglyMeasurable_const]; rfl
  rw [hf_int, hg_int]; exact one_ne_zero
end HaarL1Counterexample

end Papers.arxiv_2601_17030
