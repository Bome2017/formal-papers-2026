module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ji, Guanghui Lan, "Stochastic
   Auto-conditioned Fast Gradient Methods with Optimal Rates", arXiv:2604.06525,
   https://arxiv.org/abs/2604.06525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Stochastic Auto-Conditioned Fast Gradient Methods

This module defines the mathematical objects of Algorithm 1 (Stochastic AC-FGM) and Sections 2–3 of
`arXiv:2604.06525` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Composite objective, proximal mapping, reduced gradient, and anchored proximal step**:
   `hExt`, `compositeObj`, `IsMinimizerOn`, `proxMapping`, `reducedGradient`, `anchoredProxStep`,
   together with Ghadimi–Lan's nonexpansiveness lemma (`norm_reducedGradient_sub_le`) and the
   first-order optimality inequality (`anchoredProxStep_optimality`).
2. **Stochastic mini-batch and empirical smoothness estimators**:
   `batchAvg`, `gradDiffBatch`, `empTaylorRem`, `empLocalSmooth`, `popLocalSmooth`,
   `sampleLocalSmooth`, `avgSampleLocalSmooth`, and `gradNoiseSq`.
3. **Algorithmic parameter sequences, stepsize rules, and filtrations**:
   `gammaProd`, `zetaSeq`, `guardedMin`, `stepsizeFixedN`, `stepsizeAnytime`, `hatLSeq`,
   `hatLFixedN`, `hatLAnytime`, `hatLAnytimeSharp`, `vMax`, `aSeq`, universal constants
   (`cFixedN`, `ctildeFixedN`, `cAnytime`, `ctildeAnytime`, `cLambda`, `ctildeLambda`),
   initial optimality gaps (`D0SqFixedN`, `D0SqAnytime`), and the 3-stage filtration helpers
   (`fFull`, `fStep1`, `fStep2`, `fFullFiltration`).

## Main declarations

* `Papers.«arxiv-2604.06525».hExt`
* `Papers.«arxiv-2604.06525».compositeObj`
* `Papers.«arxiv-2604.06525».IsMinimizerOn`
* `Papers.«arxiv-2604.06525».proxMapping`
* `Papers.«arxiv-2604.06525».reducedGradient`
* `Papers.«arxiv-2604.06525».norm_reducedGradient_sub_le`
* `Papers.«arxiv-2604.06525».anchoredProxStep`
* `Papers.«arxiv-2604.06525».anchoredProxStep_optimality`
* `Papers.«arxiv-2604.06525».batchAvg`
* `Papers.«arxiv-2604.06525».gradDiffBatch`
* `Papers.«arxiv-2604.06525».empTaylorRem`
* `Papers.«arxiv-2604.06525».empLocalSmooth`
* `Papers.«arxiv-2604.06525».popLocalSmooth`
* `Papers.«arxiv-2604.06525».sampleLocalSmooth`
* `Papers.«arxiv-2604.06525».avgSampleLocalSmooth`
* `Papers.«arxiv-2604.06525».gradNoiseSq`
* `Papers.«arxiv-2604.06525».gammaProd`
* `Papers.«arxiv-2604.06525».zetaSeq`
* `Papers.«arxiv-2604.06525».stepsizeFixedN`
* `Papers.«arxiv-2604.06525».stepsizeAnytime`
* `Papers.«arxiv-2604.06525».hatLFixedN`
* `Papers.«arxiv-2604.06525».hatLAnytime`
* `Papers.«arxiv-2604.06525».hatLAnytimeSharp`
* `Papers.«arxiv-2604.06525».vMax`
* `Papers.«arxiv-2604.06525».aSeq`
* `Papers.«arxiv-2604.06525».fFullFiltration`

## Source correspondence

* `main.tex` (`arXiv:2604.06525`),
  `\label{eqn:main-p}`, `\label{alg:main-single-objective-stochastic}`,
  `\label{eqn:stochastic-gradient}`, `\label{eqn:gradient-step-stochastic}`,
  `\label{eqn:empirical first-order taylor remainder}`, `\label{eqn:sample-wise-Lk-mini-batch}`,
  `\label{def:filtration}`, `\label{eqn:L-k}`, `\label{eqn:bar-L-k}`,
  `\label{eqn:largest-var-lip}`, `\label{eqn:constant}`, `\label{eqn:chocie D}`,
  `\label{eqn:reduced-gradient}`, `\label{eqn:eta-cor1-const}`,
  `\label{eqn:constant-exp-p}`, `\label{eqn:chocie D-case2}`, `\label{eqn:stepsize-5}`,
  `\label{eqn:constant-high-p}`, `\label{eqn:conclusion-stepsize-N-unknown}`,
  `\label{eqn:e-k}`, `\label{ean:Gamma}`, `\label{eqn:beta-k}`,
  `\label{lem:stochastic-true-gradient}`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2604_06525

/-! ### 1. Composite objective, proximal mapping, reduced gradient, and anchored proximal step -/

section CompositeObjective

variable {E : Type*}

/-- Extended-real regularizer `h + ι_X` equal to `(h z : EReal)` on `X` and `⊤` off `X`. -/
def hExt (X : Set E) (h : E → ℝ) (z : E) : EReal := by
  classical exact if z ∈ X then (h z : EReal) else ⊤

/-- Defining formula for `hExt`. -/
theorem hExt_def (X : Set E) (h : E → ℝ) (z : E) :
    hExt X h z = @ite EReal (z ∈ X) (Classical.propDecidable _) (h z : EReal) ⊤ := rfl

/-- On `X`, `hExt X h z` evaluates to `(h z : EReal)`. -/
@[simp] theorem hExt_of_mem {X : Set E} {h : E → ℝ} {z : E} (hz : z ∈ X) :
    hExt X h z = (h z : EReal) := by
  classical simp [hExt_def, hz]

/-- Off `X`, `hExt X h z` evaluates to `⊤`. -/
@[simp] theorem hExt_of_notMem {X : Set E} {h : E → ℝ} {z : E} (hz : z ∉ X) :
    hExt X h z = ⊤ := by
  classical simp [hExt_def, hz]

/-- `hExt X h z` is never `⊥`. -/
@[simp] theorem hExt_ne_bot (X : Set E) (h : E → ℝ) (z : E) : hExt X h z ≠ ⊥ := by
  by_cases hz : z ∈ X <;> simp [hz]

/-- `hExt X h z ≠ ⊤` iff `z ∈ X`. -/
@[simp] theorem hExt_ne_top_iff {X : Set E} {h : E → ℝ} {z : E} :
    hExt X h z ≠ ⊤ ↔ z ∈ X := by
  by_cases hz : z ∈ X <;> simp [hz]

/-- Whenever `X` is nonempty, `hExt X h` is proper. -/
theorem isProper_hExt {X : Set E} (hX : X.Nonempty) (h : E → ℝ) :
    TauCeti.IsProper (hExt X h) := by
  rcases hX with ⟨x₀, hx₀⟩
  exact TauCeti.isProper_iff.mpr ⟨hExt_ne_bot X h, x₀, hExt_ne_top_iff.mpr hx₀⟩

/-- Convexity of the epigraph of `hExt X h` from convexity of `X` and `h` on `X`. -/
theorem convex_epigraph_hExt [AddCommMonoid E] [Module ℝ E] {X : Set E} {h : E → ℝ}
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) :
    Convex ℝ {p : E × ℝ | hExt X h p.1 ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ hp₁ ⟨x₂, r₂⟩ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have hx₁ : x₁ ∈ X := hExt_ne_top_iff.mp (ne_top_of_le_ne_top (EReal.coe_ne_top r₁) hp₁)
  have hx₂ : x₂ ∈ X := hExt_ne_top_iff.mp (ne_top_of_le_ne_top (EReal.coe_ne_top r₂) hp₂)
  rw [hExt_of_mem hx₁, EReal.coe_le_coe_iff] at hp₁
  rw [hExt_of_mem hx₂, EReal.coe_le_coe_iff] at hp₂
  have hcomb : a • x₁ + b • x₂ ∈ X := hX hx₁ hx₂ ha hb hab
  rw [hExt_of_mem hcomb, EReal.coe_le_coe_iff]
  have hconv := hh.2 hx₁ hx₂ ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  nlinarith

/-- Lower semicontinuity of `hExt X h` when `X` is closed and `h` is lower semicontinuous on `X`. -/
theorem lowerSemicontinuous_hExt [TopologicalSpace E] {X : Set E} {h : E → ℝ}
    (hX : IsClosed X) (hh : LowerSemicontinuousOn h X) :
    LowerSemicontinuous (hExt X h) := by
  intro x y hy
  by_cases hx : x ∈ X
  · rw [hExt_of_mem hx] at hy
    induction y with
    | bot => exact Eventually.of_forall fun z ↦ bot_lt_iff_ne_bot.mpr (hExt_ne_bot X h z)
    | top => exact absurd hy (not_lt_of_ge le_top)
    | coe r =>
      have hr : r < h x := EReal.coe_lt_coe_iff.mp hy
      have hnhds : ∀ᶠ z in 𝓝[X] x, r < h z := hh x hx r hr
      rw [eventually_nhdsWithin_iff] at hnhds
      filter_upwards [hnhds] with z hz
      by_cases hzx : z ∈ X
      · rw [hExt_of_mem hzx]
        exact EReal.coe_lt_coe_iff.mpr (hz hzx)
      · rw [hExt_of_notMem hzx]
        exact EReal.coe_lt_top r
  · rw [hExt_of_notMem hx] at hy
    have hmem : Xᶜ ∈ 𝓝 x := hX.isOpen_compl.mem_nhds hx
    filter_upwards [hmem] with z hz
    rw [hExt_of_notMem hz]
    exact hy

/-- Composite objective `Ψ x = f x + h x` (eq. `(eqn:main-p)`). -/
def compositeObj (f h : E → ℝ) (x : E) : ℝ := f x + h x

/-- Defining formula for `compositeObj`. -/
theorem compositeObj_def (f h : E → ℝ) (x : E) : compositeObj f h x = f x + h x := rfl

/-- Point `xStar` minimizes `Ψ` on the feasible set `X`. -/
def IsMinimizerOn (X : Set E) (Ψ : E → ℝ) (xStar : E) : Prop :=
  xStar ∈ X ∧ ∀ x ∈ X, Ψ xStar ≤ Ψ x

/-- Defining equivalence for `IsMinimizerOn`. -/
theorem isMinimizerOn_def (X : Set E) (Ψ : E → ℝ) (xStar : E) :
    IsMinimizerOn X Ψ xStar ↔ xStar ∈ X ∧ ∀ x ∈ X, Ψ xStar ≤ Ψ x := Iff.rfl

/-- Simp characterization of `IsMinimizerOn`. -/
@[simp] theorem isMinimizerOn_iff {X : Set E} {Ψ : E → ℝ} {xStar : E} :
    IsMinimizerOn X Ψ xStar ↔ xStar ∈ X ∧ ∀ x ∈ X, Ψ xStar ≤ Ψ x := Iff.rfl

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subgradient inequality for `s₀ ∈ ∂(h + ι_X)(x₀)` on `X`. -/
theorem subgradient_hExt_le {X : Set E} {h : E → ℝ} {x₀ s₀ : E}
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ E) (hExt X h) x₀)
    (hx₀ : x₀ ∈ X) {z : E} (hz : z ∈ X) :
    h x₀ + ⟪s₀, z - x₀⟫ ≤ h z := by
  have hle := TauCeti.add_le_of_mem_subdifferential (innerₗ E) hs₀ z
  rw [hExt_of_mem hx₀, hExt_of_mem hz, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  simpa only [innerₗ_apply_apply, real_inner_comm] using hle

/-- First-order convexity inequality for `f` convex on `X` with gradient `g` at `x ∈ X`. -/
theorem convexOn_add_inner_le [CompleteSpace E] {X : Set E} {f : E → ℝ} {g x y : E}
    (hf : ConvexOn ℝ X f) (hx : x ∈ X) (hy : y ∈ X) (hgrad : HasGradientAt f g x) :
    f x + ⟪g, y - x⟫ ≤ f y := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) ⟪g, y - x⟫ (0 : ℝ) := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hgrad' : HasFDerivAt f (InnerProductSpace.toDual ℝ E g) (x + (0 : ℝ) • (y - x)) := by
      simpa using hgrad.hasFDerivAt
    have hcomp := hgrad'.comp_hasDerivAt (0 : ℝ) hline
    rw [InnerProductSpace.toDual_apply_apply] at hcomp
    exact hcomp
  have hsec : ∀ t ∈ Ioo (0 : ℝ) 1, (f (x + t • (y - x)) - f x) / t ≤ f y - f x := by
    intro t ht
    have heq : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hconv := hf.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    rw [← heq] at hconv
    simp only [smul_eq_mul] at hconv
    rw [div_le_iff₀ ht.1]
    linarith
  have hlim : Tendsto (fun t : ℝ ↦ (f (x + t • (y - x)) - f x) / t) (𝓝[>] 0) (𝓝 ⟪g, y - x⟫) := by
    have h1 := hderiv.tendsto_slope_zero_right
    simpa [slope_def_field, zero_add, div_eq_inv_mul] using h1
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (f (x + t • (y - x)) - f x) / t ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hsec t ht
  have hle : ⟪g, y - x⟫ ≤ f y - f x := le_of_tendsto hlim hev
  linarith

/-- Proximal mapping `𝒫(u, y, c) = argmin_{x ∈ X} { ⟨y, x⟩ + h(x) + (1 / (2c)) ‖x - u‖² }`
(eq. `(eqn:reduced-gradient)`), realized via `TauCeti.proxGradStep`. -/
def proxMapping (X : Set E) (h : E → ℝ) (u y : E) (c : ℝ) : E :=
  TauCeti.proxGradStep (fun _ ↦ y) (hExt X h) (Real.toNNReal c) u

/-- Defining formula for `proxMapping`. -/
theorem proxMapping_def (X : Set E) (h : E → ℝ) (u y : E) (c : ℝ) :
    proxMapping X h u y c =
      TauCeti.proxGradStep (fun _ ↦ y) (hExt X h) (Real.toNNReal c) u := rfl

/-- Reduced gradient `𝒢(x, y, c) = (1 / c) (x - 𝒫(x, y, c))` (eq. `(eqn:reduced-gradient)`),
realized via `TauCeti.gradMapping`. -/
def reducedGradient (X : Set E) (h : E → ℝ) (x y : E) (c : ℝ) : E :=
  TauCeti.gradMapping (fun _ ↦ y) (hExt X h) (Real.toNNReal c) x

/-- Defining formula for `reducedGradient`. -/
theorem reducedGradient_def (X : Set E) (h : E → ℝ) (x y : E) (c : ℝ) :
    reducedGradient X h x y c =
      TauCeti.gradMapping (fun _ ↦ y) (hExt X h) (Real.toNNReal c) x := rfl

/-- For `0 < c`, `reducedGradient X h x y c = c⁻¹ • (x - proxMapping X h x y c)`. -/
theorem reducedGradient_eq_smul_sub {X : Set E} {h : E → ℝ} {x y : E} {c : ℝ} (hc : 0 < c) :
    reducedGradient X h x y c = c⁻¹ • (x - proxMapping X h x y c) := by
  have hnn : Real.toNNReal c ≠ 0 := by
    intro h0
    have := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h0
    simp [Real.coe_toNNReal c hc.le] at this
    linarith
  simp only [reducedGradient_def, TauCeti.gradMapping_def, hnn, ↓reduceIte, proxMapping_def,
    Real.coe_toNNReal c hc.le]

/-- **Nonexpansiveness of the reduced gradient** (`\label{lem:stochastic-true-gradient}`,
Ghadimi–Lan 2016 Lemma 4): for `0 < c` and proper convex lower-semicontinuous `h + ι_X` on a
Hilbert space, `‖𝒢(x, y₁, c) - 𝒢(x, y₂, c)‖ ≤ ‖y₁ - y₂‖`. -/
theorem norm_reducedGradient_sub_le [CompleteSpace E] {X : Set E} {h : E → ℝ}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X)
    {x y₁ y₂ : E} {c : ℝ} (hc : 0 < c) :
    ‖reducedGradient X h x y₁ c - reducedGradient X h x y₂ c‖ ≤ ‖y₁ - y₂‖ := by
  have hτ : 0 < Real.toNNReal c := Real.toNNReal_pos.mpr hc
  have hlip := TauCeti.lipschitzWith_proximalMap (isProper_hExt hX_ne h)
    (convex_epigraph_hExt hX_conv hh_conv) (lowerSemicontinuous_hExt hX_closed hh_lsc) hτ
  have hdiff : reducedGradient X h x y₁ c - reducedGradient X h x y₂ c =
      c⁻¹ • (proxMapping X h x y₂ c - proxMapping X h x y₁ c) := by
    rw [reducedGradient_eq_smul_sub hc, reducedGradient_eq_smul_sub hc, ← smul_sub]
    congr 1
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
  have hprox : ‖proxMapping X h x y₂ c - proxMapping X h x y₁ c‖ ≤
      ‖(x - c • y₂) - (x - c • y₁)‖ := by
    have hdist := hlip.dist_le_mul (x - c • y₂) (x - c • y₁)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hdist
    simpa only [proxMapping_def, TauCeti.proxGradStep_def, Real.coe_toNNReal c hc.le] using hdist
  have hrhs : ‖(x - c • y₂) - (x - c • y₁)‖ = c * ‖y₁ - y₂‖ := by
    have heq : (x - c • y₂) - (x - c • y₁) = c • (y₁ - y₂) := by
      rw [smul_sub]; abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  calc
    c⁻¹ * ‖proxMapping X h x y₂ c - proxMapping X h x y₁ c‖
      ≤ c⁻¹ * (c * ‖y₁ - y₂‖) := by
        gcongr; exact hprox.trans_eq hrhs
    _ = ‖y₁ - y₂‖ := by field_simp [hc.ne']

/-- Anchored proximal update `z_k = argmin_{z ∈ X} { ⟨g, z⟩ + h(z) + (1/(2η)) ‖yPrev - z‖² +
(γ/(2η)) ‖y₀ - z‖² }` (eq. `(eqn:gradient-step-stochastic)`), expressed via `TauCeti.proximalMap`
by completing the square. -/
def anchoredProxStep (X : Set E) (h : E → ℝ) (yPrev y₀ g : E) (η γ : ℝ) : E :=
  TauCeti.proximalMap (hExt X h) (Real.toNNReal (η / (1 + γ)))
    ((1 + γ)⁻¹ • (yPrev + γ • y₀ - η • g))

/-- Defining formula for `anchoredProxStep`. -/
theorem anchoredProxStep_def (X : Set E) (h : E → ℝ) (yPrev y₀ g : E) (η γ : ℝ) :
    anchoredProxStep X h yPrev y₀ g η γ =
      TauCeti.proximalMap (hExt X h) (Real.toNNReal (η / (1 + γ)))
        ((1 + γ)⁻¹ • (yPrev + γ • y₀ - η • g)) := rfl

/-- When `γ = 0` and `0 ≤ η`, `anchoredProxStep` reduces to `proxMapping`. -/
theorem anchoredProxStep_zero_gamma {X : Set E} {h : E → ℝ} {yPrev y₀ g : E} {η : ℝ}
    (hη : 0 ≤ η) :
    anchoredProxStep X h yPrev y₀ g η 0 = proxMapping X h yPrev g η := by
  simp [anchoredProxStep_def, proxMapping_def, TauCeti.proxGradStep_def,
    Real.coe_toNNReal η hη]

/-- When `γ = 0` and `0 < η`, `yPrev - z_k = η • 𝒢(yPrev, g, η)`. -/
theorem sub_anchoredProxStep_zero_gamma {X : Set E} {h : E → ℝ} {yPrev y₀ g : E} {η : ℝ}
    (hη : 0 < η) :
    yPrev - anchoredProxStep X h yPrev y₀ g η 0 = η • reducedGradient X h yPrev g η := by
  rw [anchoredProxStep_zero_gamma hη.le, reducedGradient_eq_smul_sub hη, smul_smul,
    mul_inv_cancel₀ hη.ne', one_smul]

/-- The anchored proximal step always lands inside the feasible set `X`. -/
theorem anchoredProxStep_mem [CompleteSpace E] {X : Set E} {h : E → ℝ}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X)
    {yPrev y₀ g : E} {η γ : ℝ} (hη : 0 < η) (hγ : 0 ≤ γ) :
    anchoredProxStep X h yPrev y₀ g η γ ∈ X := by
  have hτ : 0 < Real.toNNReal (η / (1 + γ)) := Real.toNNReal_pos.mpr (div_pos hη (by linarith))
  have hne := TauCeti.apply_proximalMap_ne_top (isProper_hExt hX_ne h)
    (convex_epigraph_hExt hX_conv hh_conv) (lowerSemicontinuous_hExt hX_closed hh_lsc) hτ
    ((1 + γ)⁻¹ • (yPrev + γ • y₀ - η • g))
  exact hExt_ne_top_iff.mp hne

/-- **First-order optimality inequality for the anchored proximal step** (eq. `(eqn:optimality-k)`):
for `0 < η`, `0 ≤ γ`, and any `z ∈ X`,
`h zK - h z ≤ ⟪g + η⁻¹ • (zK - yPrev) + (γ / η) • (zK - y₀), z - zK⟫`. -/
theorem anchoredProxStep_optimality [CompleteSpace E] {X : Set E} {h : E → ℝ}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X)
    {yPrev y₀ g : E} {η γ : ℝ} (hη : 0 < η) (hγ : 0 ≤ γ) {z : E} (hz : z ∈ X) :
    let zK := anchoredProxStep X h yPrev y₀ g η γ
    h zK - h z ≤ ⟪g + η⁻¹ • (zK - yPrev) + (γ / η) • (zK - y₀), z - zK⟫ := by
  intro zK
  have h1γ : 0 < 1 + γ := by linarith
  have hτ_pos : 0 < η / (1 + γ) := div_pos hη h1γ
  have hτ : 0 < Real.toNNReal (η / (1 + γ)) := Real.toNNReal_pos.mpr hτ_pos
  set u : E := (1 + γ)⁻¹ • (yPrev + γ • y₀ - η • g)
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential (isProper_hExt hX_ne h)
    (convex_epigraph_hExt hX_conv hh_conv) (lowerSemicontinuous_hExt hX_closed hh_lsc) hτ u
  have hzK_mem : zK ∈ X :=
    anchoredProxStep_mem hX_ne hX_closed hX_conv hh_conv hh_lsc hη hγ
  have hineq := subgradient_hExt_le hsub hzK_mem hz
  have hvec : ((Real.toNNReal (η / (1 + γ)) : ℝ)⁻¹ • (u - zK)) =
      -(g + η⁻¹ • (zK - yPrev) + (γ / η) • (zK - y₀)) := by
    rw [Real.coe_toNNReal _ hτ_pos.le, inv_div]
    dsimp only [u]
    have hmul1 : (1 + γ) / η * (1 + γ)⁻¹ = η⁻¹ := by field_simp [h1γ.ne', hη.ne']
    rw [smul_sub, smul_smul, hmul1, smul_sub, smul_add, smul_smul, smul_smul,
      inv_mul_cancel₀ hη.ne', one_smul]
    have hcoeff : (1 + γ) / η = η⁻¹ + γ / η := by ring
    rw [hcoeff, add_smul, smul_sub, smul_sub]
    have hmul : η⁻¹ * γ = γ / η := by ring
    rw [hmul]
    abel
  change h zK + ⟪(Real.toNNReal (η / (1 + γ)) : ℝ)⁻¹ • (u - zK), z - zK⟫ ≤ h z at hineq
  rw [hvec, inner_neg_left] at hineq
  linarith

end CompositeObjective

/-! ### 2. Stochastic mini-batch and empirical smoothness estimators -/

section Estimators

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Mini-batch average stochastic gradient `G_k = (1 / m) ∑_{i=1}^m G(x, ξ_i)`
(eq. `(eqn:stochastic-gradient)`). -/
def batchAvg (G : E → Ξ → E) (x : E) (m : ℕ) (ξ : ℕ → Ξ) : E :=
  (m : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 m, G x (ξ i)

/-- Defining formula for `batchAvg`. -/
theorem batchAvg_def (G : E → Ξ → E) (x : E) (m : ℕ) (ξ : ℕ → Ξ) :
    batchAvg G x m ξ = (m : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 m, G x (ξ i) := rfl

/-- Empirical stochastic gradient difference
`ΔG(xCurr, ξBar) = (1 / n) ∑_{i=1}^n (G(xCurr, ξBar_i) - G(xPrev, ξBar_i))`. -/
def gradDiffBatch (G : E → Ξ → E) (xPrev xCurr : E) (n : ℕ) (ξBar : ℕ → Ξ) : E :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, (G xCurr (ξBar i) - G xPrev (ξBar i))

/-- Defining formula for `gradDiffBatch`. -/
theorem gradDiffBatch_def (G : E → Ξ → E) (xPrev xCurr : E) (n : ℕ) (ξBar : ℕ → Ξ) :
    gradDiffBatch G xPrev xCurr n ξBar =
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n, (G xCurr (ξBar i) - G xPrev (ξBar i)) := rfl

/-- Empirical first-order Taylor remainder
`T(xCurr, ξHat) = (1 / n) ∑_{i=1}^n (F(xPrev, ξHat_i) - F(xCurr, ξHat_i) - ⟨G(xCurr, ξHat_i),
xPrev - xCurr⟩)` (eq. `(eqn:empirical first-order taylor remainder)`). -/
def empTaylorRem (F : E → Ξ → ℝ) (G : E → Ξ → E) (xPrev xCurr : E) (n : ℕ) (ξHat : ℕ → Ξ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
    (F xPrev (ξHat i) - F xCurr (ξHat i) - ⟪G xCurr (ξHat i), xPrev - xCurr⟫)

/-- Defining formula for `empTaylorRem`. -/
theorem empTaylorRem_def (F : E → Ξ → ℝ) (G : E → Ξ → E) (xPrev xCurr : E) (n : ℕ)
    (ξHat : ℕ → Ξ) :
    empTaylorRem F G xPrev xCurr n ξHat =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n,
        (F xPrev (ξHat i) - F xCurr (ξHat i) - ⟪G xCurr (ξHat i), xPrev - xCurr⟫) := rfl

/-- Empirical local cocoercivity-based smoothness estimator `L̄_k = ‖ΔG‖² / (2 T)` with `0/0 = 0`
(eq. `(eqn:sample-wise-Lk-mini-batch)`). -/
def empLocalSmooth (dg : E) (tRem : ℝ) : ℝ :=
  ‖dg‖ ^ 2 / (2 * tRem)

omit [InnerProductSpace ℝ E] in
/-- Defining formula for `empLocalSmooth`. -/
theorem empLocalSmooth_def (dg : E) (tRem : ℝ) :
    empLocalSmooth dg tRem = ‖dg‖ ^ 2 / (2 * tRem) := rfl

omit [InnerProductSpace ℝ E] in
/-- Nonnegativity of `empLocalSmooth` whenever `0 ≤ tRem`. -/
theorem empLocalSmooth_nonneg {dg : E} {tRem : ℝ} (ht : 0 ≤ tRem) :
    0 ≤ empLocalSmooth dg tRem := by
  rw [empLocalSmooth_def]
  positivity

/-- Population local smoothness `L_k = 2 (f(xPrev) - f(xCurr) - ⟨∇f(xCurr), xPrev - xCurr⟩) /
‖xCurr - xPrev‖²` with `0/0 = 0` (eq. `(eqn:L-k)`). -/
def popLocalSmooth (f : E → ℝ) (gradF : E → E) (xPrev xCurr : E) : ℝ :=
  2 * (f xPrev - f xCurr - ⟪gradF xCurr, xPrev - xCurr⟫) / ‖xCurr - xPrev‖ ^ 2

/-- Defining formula for `popLocalSmooth`. -/
theorem popLocalSmooth_def (f : E → ℝ) (gradF : E → E) (xPrev xCurr : E) :
    popLocalSmooth f gradF xPrev xCurr =
      2 * (f xPrev - f xCurr - ⟪gradF xCurr, xPrev - xCurr⟫) / ‖xCurr - xPrev‖ ^ 2 := rfl

/-- Multiplying `popLocalSmooth` by `‖xCurr - xPrev‖²` recovers twice the Taylor remainder
(including when `xCurr = xPrev`, where both sides vanish). -/
theorem popLocalSmooth_mul_norm_sq (f : E → ℝ) (gradF : E → E) (xPrev xCurr : E) :
    popLocalSmooth f gradF xPrev xCurr * ‖xCurr - xPrev‖ ^ 2 =
      2 * (f xPrev - f xCurr - ⟪gradF xCurr, xPrev - xCurr⟫) := by
  rw [popLocalSmooth_def]
  by_cases h : xCurr = xPrev
  · subst h; simp
  · have hne : ‖xCurr - xPrev‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    exact div_mul_cancel₀ _ hne

/-- Sample-wise local smoothness `ℓ_k(ξ)` (eq. `(eqn:L-k)`). -/
def sampleLocalSmooth (F : E → Ξ → ℝ) (G : E → Ξ → E) (xPrev xCurr : E) (ξ : Ξ) : ℝ :=
  2 * (F xPrev ξ - F xCurr ξ - ⟪G xCurr ξ, xPrev - xCurr⟫) / ‖xCurr - xPrev‖ ^ 2

/-- Defining formula for `sampleLocalSmooth`. -/
theorem sampleLocalSmooth_def (F : E → Ξ → ℝ) (G : E → Ξ → E) (xPrev xCurr : E) (ξ : Ξ) :
    sampleLocalSmooth F G xPrev xCurr ξ =
      2 * (F xPrev ξ - F xCurr ξ - ⟪G xCurr ξ, xPrev - xCurr⟫) / ‖xCurr - xPrev‖ ^ 2 := rfl

/-- Mini-batch sample local smoothness `L̃_k = (1 / n) ∑_{i=1}^n ℓ_k(ξHat_i)`
(eq. `(eqn:bar-L-k)`). -/
def avgSampleLocalSmooth (F : E → Ξ → ℝ) (G : E → Ξ → E) (xPrev xCurr : E) (n : ℕ)
    (ξHat : ℕ → Ξ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, sampleLocalSmooth F G xPrev xCurr (ξHat i)

/-- Defining formula for `avgSampleLocalSmooth`. -/
theorem avgSampleLocalSmooth_def (F : E → Ξ → ℝ) (G : E → Ξ → E) (xPrev xCurr : E) (n : ℕ)
    (ξHat : ℕ → Ξ) :
    avgSampleLocalSmooth F G xPrev xCurr n ξHat =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, sampleLocalSmooth F G xPrev xCurr (ξHat i) := rfl

/-- Multiplying `avgSampleLocalSmooth` by `‖xCurr - xPrev‖²` recovers `2 * empTaylorRem` (including
when `xCurr = xPrev`, where both sides vanish). -/
theorem avgSampleLocalSmooth_mul_norm_sq (F : E → Ξ → ℝ) (G : E → Ξ → E) (xPrev xCurr : E)
    (n : ℕ) (ξHat : ℕ → Ξ) :
    avgSampleLocalSmooth F G xPrev xCurr n ξHat * ‖xCurr - xPrev‖ ^ 2 =
      2 * empTaylorRem F G xPrev xCurr n ξHat := by
  rw [avgSampleLocalSmooth_def, empTaylorRem_def]
  by_cases h : xCurr = xPrev
  · subst h; simp
  · have hne : ‖xCurr - xPrev‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    rw [mul_assoc, Finset.sum_mul]
    have hsum : ∑ i ∈ Finset.Icc 1 n,
        sampleLocalSmooth F G xPrev xCurr (ξHat i) * ‖xCurr - xPrev‖ ^ 2 =
        2 * ∑ i ∈ Finset.Icc 1 n,
          (F xPrev (ξHat i) - F xCurr (ξHat i) - ⟪G xCurr (ξHat i), xPrev - xCurr⟫) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sampleLocalSmooth_def, div_mul_cancel₀ _ hne]
    rw [hsum]
    ring

/-- Combined squared stochastic gradient error `‖Δ_k‖` (eq. `(eqn:e-k)`), expressed in terms of the
four mini-batch error vectors `d₁, d₂, d₃, d₄`. -/
def gradNoiseSq (d₁ d₂ d₃ d₄ : E) : ℝ :=
  ‖d₁‖ ^ 2 + ‖d₂‖ ^ 2 + ‖d₃‖ ^ 2 + ‖d₄‖ ^ 2

omit [InnerProductSpace ℝ E] in
/-- Defining formula for `gradNoiseSq`. -/
theorem gradNoiseSq_def (d₁ d₂ d₃ d₄ : E) :
    gradNoiseSq d₁ d₂ d₃ d₄ = ‖d₁‖ ^ 2 + ‖d₂‖ ^ 2 + ‖d₃‖ ^ 2 + ‖d₄‖ ^ 2 := rfl

omit [InnerProductSpace ℝ E] in
/-- Nonnegativity of `gradNoiseSq`. -/
theorem gradNoiseSq_nonneg (d₁ d₂ d₃ d₄ : E) : 0 ≤ gradNoiseSq d₁ d₂ d₃ d₄ := by
  rw [gradNoiseSq_def]
  positivity

end Estimators

/-! ### 3. Parameter sequences, stepsize policies, and universal constants -/

section Parameters

/-- Anchor decay product `Γ_k` (eq. `(ean:Gamma)`): `Γ_0 = Γ_1 = 1` and
`Γ_k = Γ_{k-1} (1 - β_k γ_k / (1 + γ_k))` for `k ≥ 2`. -/
def gammaProd (β γ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => gammaProd β γ (k + 1) * (1 - β (k + 2) * γ (k + 2) / (1 + γ (k + 2)))

/-- `gammaProd` at `0` equals `1`. -/
@[simp] theorem gammaProd_zero (β γ : ℕ → ℝ) : gammaProd β γ 0 = 1 := rfl

/-- `gammaProd` at `1` equals `1`. -/
@[simp] theorem gammaProd_one (β γ : ℕ → ℝ) : gammaProd β γ 1 = 1 := rfl

/-- Step recurrence for `gammaProd` at `k + 2`. -/
theorem gammaProd_succ_succ (β γ : ℕ → ℝ) (k : ℕ) :
    gammaProd β γ (k + 2) =
      gammaProd β γ (k + 1) * (1 - β (k + 2) * γ (k + 2) / (1 + γ (k + 2))) := rfl

/-- Auxiliary sequence `ζ_k = (1 + γ_k (1 - β)) / (1 + γ_{k-1})` (eq. `(eqn:beta-k)`). -/
def zetaSeq (β : ℝ) (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 + γ k * (1 - β)) / (1 + γ (k - 1))

/-- Defining formula for `zetaSeq`. -/
theorem zetaSeq_def (β : ℝ) (γ : ℕ → ℝ) (k : ℕ) :
    zetaSeq β γ k = (1 + γ k * (1 - β)) / (1 + γ (k - 1)) := rfl

/-- Division-guarded minimum `min (cap / barL) growth` treating `barL ≤ 0` as `+∞`. -/
def guardedMin (cap barL growth : ℝ) : ℝ :=
  if barL ≤ 0 then growth else min (cap / barL) growth

/-- Defining formula for `guardedMin`. -/
theorem guardedMin_def (cap barL growth : ℝ) :
    guardedMin cap barL growth = if barL ≤ 0 then growth else min (cap / barL) growth := rfl

/-- `guardedMin` is always bounded above by `growth`. -/
theorem guardedMin_le_growth (cap barL growth : ℝ) : guardedMin cap barL growth ≤ growth := by
  rw [guardedMin_def]
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

/-- For `barL ≥ 0` and `0 ≤ cap`, `guardedMin cap barL growth * barL ≤ cap` whenever
`0 ≤ growth` (or `0 < barL`). -/
theorem guardedMin_mul_le {cap barL growth : ℝ} (hcap : 0 ≤ cap) (hbarL : 0 ≤ barL) :
    guardedMin cap barL growth * barL ≤ cap := by
  rw [guardedMin_def]
  split_ifs with h0
  · have hbarL0 : barL = 0 := le_antisymm h0 hbarL
    simpa [hbarL0] using hcap
  · push Not at h0
    calc
      min (cap / barL) growth * barL ≤ (cap / barL) * barL :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) h0.le
      _ = cap := div_mul_cancel₀ cap h0.ne'

/-- Positivity of `guardedMin cap barL growth` when `0 < cap` and `0 < growth`. -/
theorem guardedMin_pos {cap barL growth : ℝ} (hcap : 0 < cap) (hgrowth : 0 < growth) :
    0 < guardedMin cap barL growth := by
  rw [guardedMin_def]
  split_ifs with h0
  · exact hgrowth
  · push Not at h0
    exact lt_min (div_pos hcap h0) hgrowth

/-- Lower bound for `guardedMin cap barL growth`: if `l ≤ growth` and `l * barL ≤ cap` with
`0 ≤ barL`, then `l ≤ guardedMin cap barL growth`. -/
theorem le_guardedMin {cap barL growth l : ℝ} (hgrowth : l ≤ growth)
    (hcap : 0 < barL → l ≤ cap / barL) :
    l ≤ guardedMin cap barL growth := by
  rw [guardedMin_def]
  split_ifs with h0
  · exact hgrowth
  · push Not at h0
    exact le_min (hcap h0) hgrowth

/-- Adaptive stepsize policy for the fixed-horizon regime `γ_k ≡ 0` (eq. `(eqn:eta-cor1-const)`). -/
def stepsizeFixedN (β η₁ : ℝ) (barL : ℕ → ℝ) : ℕ → ℝ
  | 0 => η₁
  | 1 => η₁
  | 2 => guardedMin (1 / 16) (barL 1) (min (2 * (1 - β) * η₁) (2 * η₁ / β))
  | k + 3 => guardedMin (((k + 2 : ℕ) : ℝ) / 16) (barL (k + 2))
      ((((k + 3 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) * stepsizeFixedN β η₁ barL (k + 2))

/-- Value of `stepsizeFixedN` at `1`. -/
@[simp] theorem stepsizeFixedN_one (β η₁ : ℝ) (barL : ℕ → ℝ) :
    stepsizeFixedN β η₁ barL 1 = η₁ := rfl

/-- Value of `stepsizeFixedN` at `2`. -/
theorem stepsizeFixedN_two (β η₁ : ℝ) (barL : ℕ → ℝ) :
    stepsizeFixedN β η₁ barL 2 =
      guardedMin (1 / 16) (barL 1) (min (2 * (1 - β) * η₁) (2 * η₁ / β)) := rfl

/-- Recurrence for `stepsizeFixedN` at `k + 3`. -/
theorem stepsizeFixedN_succ_succ_succ (β η₁ : ℝ) (barL : ℕ → ℝ) (k : ℕ) :
    stepsizeFixedN β η₁ barL (k + 3) =
      guardedMin (((k + 2 : ℕ) : ℝ) / 16) (barL (k + 2))
        ((((k + 3 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) * stepsizeFixedN β η₁ barL (k + 2)) := rfl

/-- Adaptive stepsize policy for the anytime regime `γ_k = 1 / k` (eq. `(eqn:stepsize-5)`). -/
def stepsizeAnytime (β η₁ : ℝ) (barL : ℕ → ℝ) : ℕ → ℝ
  | 0 => η₁
  | 1 => η₁
  | 2 => guardedMin (1 / 16) (barL 1) (2 * (1 - β) / (3 - β) * η₁)
  | k + 3 => guardedMin (((k + 2 : ℕ) : ℝ) / 16) (barL (k + 2))
      ((((k + 2 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) + 2 - β) / (((k + 3 : ℕ) : ℝ) ^ 2)) *
        stepsizeAnytime β η₁ barL (k + 2))

/-- Value of `stepsizeAnytime` at `1`. -/
@[simp] theorem stepsizeAnytime_one (β η₁ : ℝ) (barL : ℕ → ℝ) :
    stepsizeAnytime β η₁ barL 1 = η₁ := rfl

/-- Value of `stepsizeAnytime` at `2`. -/
theorem stepsizeAnytime_two (β η₁ : ℝ) (barL : ℕ → ℝ) :
    stepsizeAnytime β η₁ barL 2 =
      guardedMin (1 / 16) (barL 1) (2 * (1 - β) / (3 - β) * η₁) := rfl

/-- Recurrence for `stepsizeAnytime` at `k + 3`. -/
theorem stepsizeAnytime_succ_succ_succ (β η₁ : ℝ) (barL : ℕ → ℝ) (k : ℕ) :
    stepsizeAnytime β η₁ barL (k + 3) =
      guardedMin (((k + 2 : ℕ) : ℝ) / 16) (barL (k + 2))
        ((((k + 2 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) + 2 - β) / (((k + 3 : ℕ) : ℝ) ^ 2)) *
          stepsizeAnytime β η₁ barL (k + 2)) := rfl

/-- Running maximum `max { base, barL 1, ..., barL N }`. -/
def hatLSeq (base : ℝ) (barL : ℕ → ℝ) : ℕ → ℝ
  | 0 => base
  | k + 1 => max (hatLSeq base barL k) (barL (k + 1))

/-- Base value of `hatLSeq`. -/
@[simp] theorem hatLSeq_zero (base : ℝ) (barL : ℕ → ℝ) : hatLSeq base barL 0 = base := rfl

/-- Step recurrence of `hatLSeq`. -/
theorem hatLSeq_succ (base : ℝ) (barL : ℕ → ℝ) (k : ℕ) :
    hatLSeq base barL (k + 1) = max (hatLSeq base barL k) (barL (k + 1)) := rfl

/-- Monotonicity of `hatLSeq`. -/
theorem monotone_hatLSeq (base : ℝ) (barL : ℕ → ℝ) : Monotone (hatLSeq base barL) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

/-- `base ≤ hatLSeq base barL k`. -/
theorem base_le_hatLSeq (base : ℝ) (barL : ℕ → ℝ) (k : ℕ) : base ≤ hatLSeq base barL k :=
  monotone_hatLSeq base barL (Nat.zero_le k)

/-- For `1 ≤ j ≤ k`, `barL j ≤ hatLSeq base barL k`. -/
theorem le_hatLSeq {base : ℝ} {barL : ℕ → ℝ} {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    barL j ≤ hatLSeq base barL k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact (le_max_right _ _).trans (monotone_hatLSeq base barL hjk)

/-- If `base ≤ M` and `∀ j ∈ Icc 1 k, barL j ≤ M`, then `hatLSeq base barL k ≤ M`. -/
theorem hatLSeq_le {base M : ℝ} {barL : ℕ → ℝ} {k : ℕ} (hbase : base ≤ M)
    (hL : ∀ j ∈ Finset.Icc 1 k, barL j ≤ M) : hatLSeq base barL k ≤ M := by
  induction k with
  | zero => exact hbase
  | succ m ih =>
    rw [hatLSeq_succ]
    refine max_le (ih fun j hj ↦ hL j (Finset.Icc_subset_Icc_right (Nat.le_succ m) hj)) ?_
    exact hL (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩)

/-- Trajectory smoothness envelope `L̂_N = max { 1/(32(1-β)η₁), L̄₁, ..., L̄_N }`
(eq. `(eqn:conclusion-stepsize)`). -/
def hatLFixedN (β η₁ : ℝ) (barL : ℕ → ℝ) (N : ℕ) : ℝ :=
  hatLSeq (1 / (32 * (1 - β) * η₁)) barL N

/-- Defining formula for `hatLFixedN`. -/
theorem hatLFixedN_def (β η₁ : ℝ) (barL : ℕ → ℝ) (N : ℕ) :
    hatLFixedN β η₁ barL N = hatLSeq (1 / (32 * (1 - β) * η₁)) barL N := rfl

/-- Paper's anytime trajectory smoothness envelope
`L̂_N = max { 1/(64(1-β)η₁), L̄₁, ..., L̄_N }` (eq. `(eqn:conclusion-stepsize-N-unknown)`). -/
def hatLAnytime (β η₁ : ℝ) (barL : ℕ → ℝ) (N : ℕ) : ℝ :=
  hatLSeq (1 / (64 * (1 - β) * η₁)) barL N

/-- Defining formula for `hatLAnytime`. -/
theorem hatLAnytime_def (β η₁ : ℝ) (barL : ℕ → ℝ) (N : ℕ) :
    hatLAnytime β η₁ barL N = hatLSeq (1 / (64 * (1 - β) * η₁)) barL N := rfl

/-- Sharp anytime trajectory smoothness envelope
`L̂*_N = max { (3-β)/(32(1-β)η₁), L̄₁, ..., L̄_N }` matching the initial stepsize `η₂`. -/
def hatLAnytimeSharp (β η₁ : ℝ) (barL : ℕ → ℝ) (N : ℕ) : ℝ :=
  hatLSeq ((3 - β) / (32 * (1 - β) * η₁)) barL N

/-- Defining formula for `hatLAnytimeSharp`. -/
theorem hatLAnytimeSharp_def (β η₁ : ℝ) (barL : ℕ → ℝ) (N : ℕ) :
    hatLAnytimeSharp β η₁ barL N = hatLSeq ((3 - β) / (32 * (1 - β) * η₁)) barL N := rfl

/-- Running maximum of local smoothness variances `v^{max}_k = max_{0 ≤ i ≤ k} v_i`
(eq. `(eqn:largest-var-lip)`). -/
def vMax (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => v 0
  | k + 1 => max (vMax v k) (v (k + 1))

/-- Base value of `vMax`. -/
@[simp] theorem vMax_zero (v : ℕ → ℝ) : vMax v 0 = v 0 := rfl

/-- Step recurrence of `vMax`. -/
theorem vMax_succ (v : ℕ → ℝ) (k : ℕ) : vMax v (k + 1) = max (vMax v k) (v (k + 1)) := rfl

/-- Monotonicity of `vMax`. -/
theorem monotone_vMax (v : ℕ → ℝ) : Monotone (vMax v) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

/-- For `i ≤ k`, `v i ≤ vMax v k`. -/
theorem le_vMax {v : ℕ → ℝ} {i k : ℕ} (hik : i ≤ k) : v i ≤ vMax v k := by
  cases i with
  | zero => exact monotone_vMax v (Nat.zero_le k)
  | succ m => exact (le_max_right _ _).trans (monotone_vMax v hik)

/-- Upper bound on `vMax v k`: if `∀ i ≤ k, v i ≤ M`, then `vMax v k ≤ M`. -/
theorem vMax_le {v : ℕ → ℝ} {k : ℕ} {M : ℝ} (h : ∀ i ≤ k, v i ≤ M) : vMax v k ≤ M := by
  induction k with
  | zero => exact h 0 le_rfl
  | succ m ih =>
    rw [vMax_succ]
    exact max_le (ih fun i hi ↦ h i (hi.trans (Nat.le_succ m))) (h (m + 1) le_rfl)

/-- Scaling sequence `a_k = (c̃ / β) v^{max}_k` (repaired linear-`v` form of `(eqn:max-var-n)`). -/
def aSeq (ctilde β : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ctilde / β * vMax v k

/-- Defining formula for `aSeq`. -/
theorem aSeq_def (ctilde β : ℝ) (v : ℕ → ℝ) (k : ℕ) :
    aSeq ctilde β v k = ctilde / β * vMax v k := rfl

/-- Monotonicity of `aSeq` when `0 ≤ ctilde / β`. -/
theorem monotone_aSeq {ctilde β : ℝ} (h : 0 ≤ ctilde / β) (v : ℕ → ℝ) :
    Monotone (aSeq ctilde β v) :=
  fun _ _ hij ↦ mul_le_mul_of_nonneg_left (monotone_vMax v hij) h

/-- Positivity of `aSeq` when `0 < ctilde`, `0 < β`, and `0 < v 0`. -/
theorem aSeq_pos {ctilde β : ℝ} {v : ℕ → ℝ} (hc : 0 < ctilde) (hβ : 0 < β) (hv0 : 0 < v 0)
    (k : ℕ) : 0 < aSeq ctilde β v k :=
  mul_pos (div_pos hc hβ) (lt_of_lt_of_le hv0 (le_vMax (Nat.zero_le k)))

/-- Universal constant `c = 73` for the fixed-horizon regime (eq. `(eqn:constant)`). -/
def cFixedN : ℝ := 73

/-- Defining formula for `cFixedN`. -/
theorem cFixedN_def : cFixedN = 73 := rfl

/-- Universal constant `c̃ = 1728` for the fixed-horizon regime (eq. `(eqn:constant)`). -/
def ctildeFixedN : ℝ := 1728

/-- Defining formula for `ctildeFixedN`. -/
theorem ctildeFixedN_def : ctildeFixedN = 1728 := rfl

/-- Universal constant `c = 8` for the anytime regime (eq. `(eqn:constant-exp-p)`). -/
def cAnytime : ℝ := 8

/-- Defining formula for `cAnytime`. -/
theorem cAnytime_def : cAnytime = 8 := rfl

/-- Universal constant `c̃ = 745` for the anytime regime (eq. `(eqn:constant-exp-p)`). -/
def ctildeAnytime : ℝ := 745

/-- Defining formula for `ctildeAnytime`. -/
theorem ctildeAnytime_def : ctildeAnytime = 745 := rfl

/-- Confidence-dependent constant `c_Λ = 9(1 + Λ) + 729 Λ²` (eq. `(eqn:constant-high-p)`). -/
def cLambda (Λ : ℝ) : ℝ := 9 * (1 + Λ) + 729 * Λ ^ 2

/-- Defining formula for `cLambda`. -/
theorem cLambda_def (Λ : ℝ) : cLambda Λ = 9 * (1 + Λ) + 729 * Λ ^ 2 := rfl

/-- Confidence-dependent constant `c̃_Λ = 988(1 + Λ)` (eq. `(eqn:constant-high-p)`). -/
def ctildeLambda (Λ : ℝ) : ℝ := 988 * (1 + Λ)

/-- Defining formula for `ctildeLambda`. -/
theorem ctildeLambda_def (Λ : ℝ) : ctildeLambda Λ = 988 * (1 + Λ) := rfl

/-- Initial optimality gap measure `D₀²` for the fixed-horizon regime (eq. `(eqn:chocie D)`). -/
def D0SqFixedN (η₁ gradInitNormSq distSq tildeD : ℝ) : ℝ :=
  36 * η₁ ^ 2 * gradInitNormSq + 18 * (distSq + tildeD ^ 2)

/-- Defining formula for `D0SqFixedN`. -/
theorem D0SqFixedN_def (η₁ gradInitNormSq distSq tildeD : ℝ) :
    D0SqFixedN η₁ gradInitNormSq distSq tildeD =
      36 * η₁ ^ 2 * gradInitNormSq + 18 * (distSq + tildeD ^ 2) := rfl

/-- Initial optimality gap measure `D₀²` for the anytime and high-probability regimes
(eq. `(eqn:chocie D-case2)`). -/
def D0SqAnytime (η₁ gradInitNormSq distSq tildeD : ℝ) : ℝ :=
  9 / 2 * η₁ ^ 2 * gradInitNormSq + 30 * (distSq + tildeD ^ 2)

/-- Defining formula for `D0SqAnytime`. -/
theorem D0SqAnytime_def (η₁ gradInitNormSq distSq tildeD : ℝ) :
    D0SqAnytime η₁ gradInitNormSq distSq tildeD =
      9 / 2 * η₁ ^ 2 * gradInitNormSq + 30 * (distSq + tildeD ^ 2) := rfl

end Parameters

/-! ### 4. Three-stage filtration helpers -/

section FiltrationHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Full-iteration σ-algebra `ℱ_k` inside a 3×-resolution filtration `ℱ`. -/
@[instance_reducible]
def fFull (ℱ : Filtration ℕ mΩ) (k : ℕ) : MeasurableSpace Ω := ℱ (3 * k)

/-- First intermediate σ-algebra `ℱ_{k - 2/3}` (`k ≥ 1`) inside a 3×-resolution filtration `ℱ`. -/
@[instance_reducible]
def fStep1 (ℱ : Filtration ℕ mΩ) (k : ℕ) : MeasurableSpace Ω := ℱ (3 * k - 2)

/-- Second intermediate σ-algebra `ℱ_{k - 1/3}` (`k ≥ 1`) inside a 3×-resolution filtration `ℱ`. -/
@[instance_reducible]
def fStep2 (ℱ : Filtration ℕ mΩ) (k : ℕ) : MeasurableSpace Ω := ℱ (3 * k - 1)

/-- Integer-step sub-filtration `k ↦ ℱ (3 * k)` extracted from a 3×-resolution filtration `ℱ`. -/
def fFullFiltration (ℱ : Filtration ℕ mΩ) : Filtration ℕ mΩ where
  seq k := fFull ℱ k
  mono' _ _ hij := ℱ.mono (Nat.mul_le_mul_left 3 hij)
  le' k := ℱ.le (3 * k)

/-- Defining formula for `fFullFiltration`. -/
@[simp] theorem fFullFiltration_apply (ℱ : Filtration ℕ mΩ) (k : ℕ) :
    fFullFiltration ℱ k = fFull ℱ k := rfl

/-- Ordering `ℱ_{k-1} ≤ ℱ_{k - 2/3}` for `k ≥ 1`. -/
theorem fFull_pred_le_fStep1 (ℱ : Filtration ℕ mΩ) {k : ℕ} (hk : 1 ≤ k) :
    fFull ℱ (k - 1) ≤ fStep1 ℱ k :=
  ℱ.mono (by omega)

/-- Ordering `ℱ_{k - 2/3} ≤ ℱ_{k - 1/3}` for `k ≥ 1`. -/
theorem fStep1_le_fStep2 (ℱ : Filtration ℕ mΩ) {k : ℕ} (hk : 1 ≤ k) :
    fStep1 ℱ k ≤ fStep2 ℱ k :=
  ℱ.mono (by omega)

/-- Ordering `ℱ_{k - 1/3} ≤ ℱ_k` for `k ≥ 1`. -/
theorem fStep2_le_fFull (ℱ : Filtration ℕ mΩ) {k : ℕ} (hk : 1 ≤ k) :
    fStep2 ℱ k ≤ fFull ℱ k :=
  ℱ.mono (by omega)

/-- Every stage σ-algebra is bounded by the ambient `mΩ`. -/
theorem fFull_le (ℱ : Filtration ℕ mΩ) (k : ℕ) : fFull ℱ k ≤ mΩ := ℱ.le _

/-- `fStep1 ℱ k ≤ mΩ`. -/
theorem fStep1_le (ℱ : Filtration ℕ mΩ) (k : ℕ) : fStep1 ℱ k ≤ mΩ := ℱ.le _

/-- `fStep2 ℱ k ≤ mΩ`. -/
theorem fStep2_le (ℱ : Filtration ℕ mΩ) (k : ℕ) : fStep2 ℱ k ≤ mΩ := ℱ.le _

end FiltrationHelpers

end Papers.arxiv_2604_06525
