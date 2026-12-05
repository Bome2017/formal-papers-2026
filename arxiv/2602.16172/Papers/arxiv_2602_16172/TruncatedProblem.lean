module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ran Zhang, Shunchang Su, Xue Ren, "Traveling waves for SIR model on two-dimensional lattice",
arXiv:2602.16172 (v1), https://arxiv.org/abs/2602.16172. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2602_16172.WaveSpeed

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Truncated Boundary-Value Problem and Fixed-Point Self-Mapping Operator

This module formalizes the first half of Section 3.1 (`ll. 450–548`) of Ran Zhang, Shunchang Su,
and Xue Ren, *Traveling waves for SIR model on two-dimensional lattice* (`arXiv:2602.16172v1`):

- **Truncated profile set and continuous boundary extensions**: the closed bounded convex set
  `truncWaveSet` inside `C(Set.Icc (-X) X, ℝ × ℝ)`, together with global continuous
  extensions `truncExtendS` and `truncExtendI` matching `(S⁻, I⁻)` on `(-∞, -X]`
  and held constant on `[X, ∞)`.
- **Repaired truncated operator and self-mapping lemma**: the variation-of-constants integral
  operator `truncOp` using the independent linear damping constant `γ₁ = β / α` and all
  four directional shifts in `truncH₂`, pointwise derivatives, and the self-mapping
  invariant `truncOp_mapsTo`.

## Main declarations

- `truncWaveSet`, `isClosed_truncWaveSet`, `convex_truncWaveSet`,
  `nonempty_truncWaveSet`, `truncThreshold`,
  `truncThreshold_pos`, `truncThreshold_lt_properties`.
- `truncExtend`, `truncExtendS`, `truncExtendI`,
  `continuous_truncExtend`, `abs_truncExtend_sub_le`,
  `continuous_truncExtendS`, `continuous_truncExtendI`,
  `truncExtendS_bounds`, `truncExtendI_bounds`.
- `truncRate₁`, `truncRate₂`, `truncH₁`, `truncH₂`,
  `truncOpFun₁`, `truncOpFun₂`, `truncOp`,
  `hasDerivAt_truncOpFun₁`, `hasDerivAt_truncOpFun₂`, `truncOp_mapsTo`.

## Source correspondence

Structured against `ZhangSuRen_Arxiv.tex` (`ll. 450–548`):
- `Γ_X`, `\hat{\phi}`, `\hat{\psi}` (`ll. 451–481`): `truncWaveSet`,
  `truncExtendS`, `truncExtendI`.
- `\label{TruPro}` and `𝒫 = (𝒫₁, 𝒫₂)` (`ll. 484–514`): `truncH₁`, `truncH₂`,
  `truncOpFun₁`, `truncOpFun₂`, `truncOp`.
- Self-map Lemma (`ll. 516–548`): `truncOp_mapsTo`.

## Formalization Notes

- Statement discrepancy in `\label{TruPro}` and the self-map Lemma (`ll. 488–518`): the
  published text reuses the model saturation parameter `α > 0` as the linear damping rate
  (`+ α S` and `+ α φ`) and omits the two `sin θ` shift terms from `H₂`, as well as the extension
  hats on `φ̂` in `H₁` and the outside decaying exponentials `e^{-(A/c)(ξ+X)}` on `ll. 563, 567`.
  Using the independent damping parameter `γ₁ = β / α` and including all four shift terms yields
  `truncOp_mapsTo` cleanly; an explicit counterexample to the literal `α` operator is
  given in `Papers.arxiv_2602_16172.TruncatedEstimates`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2602_16172

/-! ### 1. Truncated profile set `Γ_X` and continuous extensions -/

/-- The truncated closed convex set `Γ_X ⊆ C([-X, X], ℝ × ℝ)` of pairs `(φ, ψ)` sandwiched
between `(S⁻, I⁻)` and `(S⁺, I⁺)` and pinned to `(S⁻(-X), I⁻(-X))` at the left endpoint. -/
def truncWaveSet (P : SIRWaveParams) (θ c : ℝ) (cfg : SubSuperConfig P θ c) (X : ℝ) :
    Set C(Set.Icc (-X) X, ℝ × ℝ) :=
  { u | (∀ x : Set.Icc (-X) X,
          lowerS P cfg.ε₁ cfg.M₁ x.1 ≤ (u x).1 ∧ (u x).1 ≤ upperS P x.1 ∧
          lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ x.1 ≤ (u x).2 ∧
          (u x).2 ≤ upperI (subRootLambda₁ P θ c) cfg.I₀ x.1) ∧
        (∀ x : Set.Icc (-X) X, x.1 = -X →
          (u x).1 = lowerS P cfg.ε₁ cfg.M₁ (-X) ∧
          (u x).2 = lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ (-X)) }

lemma truncWaveSet_def (P : SIRWaveParams) (θ c : ℝ) (cfg : SubSuperConfig P θ c) (X : ℝ) :
    truncWaveSet P θ c cfg X =
      { u | (∀ x : Set.Icc (-X) X,
              lowerS P cfg.ε₁ cfg.M₁ x.1 ≤ (u x).1 ∧ (u x).1 ≤ upperS P x.1 ∧
              lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ x.1 ≤ (u x).2 ∧
              (u x).2 ≤ upperI (subRootLambda₁ P θ c) cfg.I₀ x.1) ∧
            (∀ x : Set.Icc (-X) X, x.1 = -X →
              (u x).1 = lowerS P cfg.ε₁ cfg.M₁ (-X) ∧
              (u x).2 = lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ (-X)) } :=
  rfl

@[simp, grind =]
lemma mem_truncWaveSet_iff (P : SIRWaveParams) (θ c : ℝ) (cfg : SubSuperConfig P θ c) (X : ℝ)
    (u : C(Set.Icc (-X) X, ℝ × ℝ)) :
    u ∈ truncWaveSet P θ c cfg X ↔
      (∀ x : Set.Icc (-X) X,
        lowerS P cfg.ε₁ cfg.M₁ x.1 ≤ (u x).1 ∧ (u x).1 ≤ upperS P x.1 ∧
        lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ x.1 ≤ (u x).2 ∧
        (u x).2 ≤ upperI (subRootLambda₁ P θ c) cfg.I₀ x.1) ∧
      (∀ x : Set.Icc (-X) X, x.1 = -X →
        (u x).1 = lowerS P cfg.ε₁ cfg.M₁ (-X) ∧
        (u x).2 = lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ (-X)) :=
  Iff.rfl

/-- Threshold `max (-cornerSLow cfg.ε₁ cfg.M₁) (-cornerILow cfg.ε₂ cfg.M₂)` above which `X`
places both lower-solution switching corners strictly inside `(-X, X)`. -/
noncomputable def truncThreshold {P : SIRWaveParams} {θ c : ℝ} (cfg : SubSuperConfig P θ c) : ℝ :=
  max (-cornerSLow cfg.ε₁ cfg.M₁) (-cornerILow cfg.ε₂ cfg.M₂)

lemma truncThreshold_def {P : SIRWaveParams} {θ c : ℝ} (cfg : SubSuperConfig P θ c) :
    truncThreshold cfg = max (-cornerSLow cfg.ε₁ cfg.M₁) (-cornerILow cfg.ε₂ cfg.M₂) :=
  rfl

/-- For every valid `SubSuperConfig`, `truncThreshold cfg` is strictly positive because both
lower-solution corners `𝔅₁, 𝔅₂` are strictly negative. -/
theorem truncThreshold_pos {P : SIRWaveParams} {θ c : ℝ} (cfg : SubSuperConfig P θ c) :
    0 < truncThreshold cfg :=
  lt_max_of_lt_left (neg_pos.mpr (cornerSLow_neg cfg.hε₁_pos cfg.hM₁_gt_one))

/-- Any `X > truncThreshold cfg` is strictly positive and puts `-X < 𝔅₁ < X` and
`-X < 𝔅₂ < X`. -/
theorem truncThreshold_lt_properties {P : SIRWaveParams} {θ c X : ℝ}
    {cfg : SubSuperConfig P θ c} (hX : truncThreshold cfg < X) :
    0 < X ∧ -X < cornerSLow cfg.ε₁ cfg.M₁ ∧ cornerSLow cfg.ε₁ cfg.M₁ < X ∧
      -X < cornerILow cfg.ε₂ cfg.M₂ ∧ cornerILow cfg.ε₂ cfg.M₂ < X := by
  have hXpos : 0 < X := (truncThreshold_pos cfg).trans hX
  have h1 : -cornerSLow cfg.ε₁ cfg.M₁ < X := (le_max_left _ _).trans_lt hX
  have h2 : -cornerILow cfg.ε₂ cfg.M₂ < X := (le_max_right _ _).trans_lt hX
  have hc1 : cornerSLow cfg.ε₁ cfg.M₁ < 0 := cornerSLow_neg cfg.hε₁_pos cfg.hM₁_gt_one
  have hc2 : cornerILow cfg.ε₂ cfg.M₂ < 0 := cornerILow_neg cfg.hε₂_pos cfg.hM₂_gt_one
  exact ⟨hXpos, by linarith, hc1.trans hXpos, by linarith, hc2.trans hXpos⟩

private lemma continuous_eval_Icc (X : ℝ) (x : Set.Icc (-X) X) :
    Continuous (fun u : C(Set.Icc (-X) X, ℝ × ℝ) ↦ u x) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε, hε, fun v hdist ↦ ?_⟩
  have hle : dist (v x) (u x) ≤ dist v u :=
    (ContinuousMap.dist_le (dist_nonneg (x := v) (y := u))).mp le_rfl x
  exact hle.trans_lt hdist

/-- Closedness of `truncWaveSet P θ c cfg X` in `C(Set.Icc (-X) X, ℝ × ℝ)`. -/
theorem isClosed_truncWaveSet (P : SIRWaveParams) (θ c : ℝ) (cfg : SubSuperConfig P θ c)
    (X : ℝ) : IsClosed (truncWaveSet P θ c cfg X) := by
  have hev : ∀ x : Set.Icc (-X) X, Continuous (fun u : C(Set.Icc (-X) X, ℝ × ℝ) ↦ u x) :=
    continuous_eval_Icc X
  have h1 : IsClosed { u : C(Set.Icc (-X) X, ℝ × ℝ) |
      ∀ x : Set.Icc (-X) X,
        lowerS P cfg.ε₁ cfg.M₁ x.1 ≤ (u x).1 ∧ (u x).1 ≤ upperS P x.1 ∧
        lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ x.1 ≤ (u x).2 ∧
        (u x).2 ≤ upperI (subRootLambda₁ P θ c) cfg.I₀ x.1 } := by
    rw [show { u : C(Set.Icc (-X) X, ℝ × ℝ) |
        ∀ x : Set.Icc (-X) X,
          lowerS P cfg.ε₁ cfg.M₁ x.1 ≤ (u x).1 ∧ (u x).1 ≤ upperS P x.1 ∧
          lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ x.1 ≤ (u x).2 ∧
          (u x).2 ≤ upperI (subRootLambda₁ P θ c) cfg.I₀ x.1 } =
        ⋂ x : Set.Icc (-X) X, { u : C(Set.Icc (-X) X, ℝ × ℝ) |
          lowerS P cfg.ε₁ cfg.M₁ x.1 ≤ (u x).1 ∧ (u x).1 ≤ upperS P x.1 ∧
          lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ x.1 ≤ (u x).2 ∧
          (u x).2 ≤ upperI (subRootLambda₁ P θ c) cfg.I₀ x.1 } by ext; simp]
    refine isClosed_iInter fun x ↦ ?_
    have hc1 : Continuous (fun u : C(Set.Icc (-X) X, ℝ × ℝ) ↦ (u x).1) :=
      continuous_fst.comp (hev x)
    have hc2 : Continuous (fun u : C(Set.Icc (-X) X, ℝ × ℝ) ↦ (u x).2) :=
      continuous_snd.comp (hev x)
    exact (isClosed_le continuous_const hc1).inter
      ((isClosed_le hc1 continuous_const).inter
        ((isClosed_le continuous_const hc2).inter (isClosed_le hc2 continuous_const)))
  have h2 : IsClosed { u : C(Set.Icc (-X) X, ℝ × ℝ) |
      ∀ x : Set.Icc (-X) X, x.1 = -X →
        (u x).1 = lowerS P cfg.ε₁ cfg.M₁ (-X) ∧
        (u x).2 = lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ (-X) } := by
    rw [show { u : C(Set.Icc (-X) X, ℝ × ℝ) |
        ∀ x : Set.Icc (-X) X, x.1 = -X →
          (u x).1 = lowerS P cfg.ε₁ cfg.M₁ (-X) ∧
          (u x).2 = lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ (-X) } =
        ⋂ x : Set.Icc (-X) X, ⋂ _ : x.1 = -X, { u : C(Set.Icc (-X) X, ℝ × ℝ) |
          (u x).1 = lowerS P cfg.ε₁ cfg.M₁ (-X) ∧
          (u x).2 = lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ (-X) } by ext; simp]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_
    have hc1 : Continuous (fun u : C(Set.Icc (-X) X, ℝ × ℝ) ↦ (u x).1) :=
      continuous_fst.comp (hev x)
    have hc2 : Continuous (fun u : C(Set.Icc (-X) X, ℝ × ℝ) ↦ (u x).2) :=
      continuous_snd.comp (hev x)
    exact (isClosed_eq hc1 continuous_const).inter (isClosed_eq hc2 continuous_const)
  exact h1.inter h2

/-- Convexity of `truncWaveSet P θ c cfg X` in `C(Set.Icc (-X) X, ℝ × ℝ)`. -/
theorem convex_truncWaveSet (P : SIRWaveParams) (θ c : ℝ) (cfg : SubSuperConfig P θ c)
    (X : ℝ) : Convex ℝ (truncWaveSet P θ c cfg X) := by
  intro u hu v hv a b ha hb hab
  rw [mem_truncWaveSet_iff] at hu hv ⊢
  have hpt : ∀ x : Set.Icc (-X) X,
      ((a • u + b • v) x).1 = a * (u x).1 + b * (v x).1 ∧
        ((a • u + b • v) x).2 = a * (u x).2 + b * (v x).2 := fun x ↦ by
    simp [smul_eq_mul]
  have hcomb_le : ∀ {l x₁ x₂ : ℝ}, l ≤ x₁ → l ≤ x₂ → l ≤ a * x₁ + b * x₂ :=
    fun {l x₁ x₂} h₁ h₂ ↦ by
      have hs : l = a * l + b * l := by linear_combination -l * hab
      linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  have hcomb_ge : ∀ {u₀ x₁ x₂ : ℝ}, x₁ ≤ u₀ → x₂ ≤ u₀ → a * x₁ + b * x₂ ≤ u₀ :=
    fun {u₀ x₁ x₂} h₁ h₂ ↦ by
      have hs : u₀ = a * u₀ + b * u₀ := by linear_combination -u₀ * hab
      linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  have hcomb_eq : ∀ y : ℝ, a * y + b * y = y := fun y ↦ by linear_combination y * hab
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have hu' := hu.1 x
    have hv' := hv.1 x
    rw [(hpt x).1, (hpt x).2]
    exact ⟨hcomb_le hu'.1 hv'.1, hcomb_ge hu'.2.1 hv'.2.1,
      hcomb_le hu'.2.2.1 hv'.2.2.1, hcomb_ge hu'.2.2.2 hv'.2.2.2⟩
  · have hu' := hu.2 x hx
    have hv' := hv.2 x hx
    rw [(hpt x).1, (hpt x).2, hu'.1, hv'.1, hu'.2, hv'.2]
    exact ⟨hcomb_eq _, hcomb_eq _⟩

/-- Nonemptiness of `truncWaveSet P θ c cfg X` witnessed by restricting `(lowerS, lowerI)`. -/
theorem nonempty_truncWaveSet (P : SIRWaveParams) (θ c : ℝ) (cfg : SubSuperConfig P θ c)
    (X : ℝ) : (truncWaveSet P θ c cfg X).Nonempty := by
  let u₀ : C(Set.Icc (-X) X, ℝ × ℝ) :=
    ⟨fun x ↦ (lowerS P cfg.ε₁ cfg.M₁ x.1, lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ x.1),
      ((continuous_lowerS P cfg.ε₁ cfg.M₁).prodMk
        (continuous_lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂)).comp continuous_subtype_val⟩
  refine ⟨u₀, ?_, ?_⟩
  · intro x
    exact ⟨le_rfl, cfg.lowerS_le_upperS x.1, le_rfl, cfg.lowerI_le_upperI x.1⟩
  · intro x hx
    simp [u₀, hx]

/-- Global extension of `φ : Set.Icc (-X) X → ℝ` to `ℝ` using `lb` on `(-∞, -X]` and constant
continuation from `X` on `[X, ∞)`. -/
noncomputable def truncExtend (X : ℝ) (φ : Set.Icc (-X) X → ℝ) (lb : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  if h : ξ ≤ -X then lb ξ
  else if h' : ξ ≤ X then φ ⟨ξ, ⟨le_of_not_ge h, h'⟩⟩
  else if hX : -X ≤ X then φ ⟨X, ⟨hX, le_rfl⟩⟩
  else lb ξ

lemma truncExtend_of_le_neg (X : ℝ) (φ : Set.Icc (-X) X → ℝ) (lb : ℝ → ℝ)
    {ξ : ℝ} (hξ : ξ ≤ -X) : truncExtend X φ lb ξ = lb ξ := by
  simp [truncExtend, hξ]

lemma truncExtend_of_mem_Icc (X : ℝ) (φ : Set.Icc (-X) X → ℝ) (lb : ℝ → ℝ)
    (heq : ∀ x : Set.Icc (-X) X, x.1 = -X → φ x = lb (-X))
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-X) X) :
    truncExtend X φ lb ξ = φ ⟨ξ, hξ⟩ := by
  by_cases hle : ξ ≤ -X
  · have h_eq : ξ = -X := le_antisymm hle hξ.1
    rw [truncExtend_of_le_neg X φ lb hle]
    exact (congrArg lb h_eq).trans (heq ⟨ξ, hξ⟩ h_eq).symm
  · simp [truncExtend, hle, hξ.2]

lemma truncExtend_of_ge (X : ℝ) (hX : 0 < X) (φ : Set.Icc (-X) X → ℝ) (lb : ℝ → ℝ)
    {ξ : ℝ} (hξ : X ≤ ξ) :
    truncExtend X φ lb ξ = φ ⟨X, ⟨by linarith, le_rfl⟩⟩ := by
  have hneg : ¬ ξ ≤ -X := by linarith
  by_cases hle : ξ ≤ X
  · have h_eq : ξ = X := le_antisymm hle hξ
    simp only [truncExtend, hneg, ↓reduceDIte, hle]
    congr 1
    exact Subtype.ext h_eq
  · have hX' : -X ≤ X := by linarith
    simp [truncExtend, hneg, hle, hX']

/-- Continuity of `truncExtend X φ lb` when `0 < X`, `φ` and `lb` are continuous, and `φ(-X) =
lb(-X)`. -/
theorem continuous_truncExtend {X : ℝ} (hX : 0 < X) {φ : Set.Icc (-X) X → ℝ} {lb : ℝ → ℝ}
    (hφ : Continuous φ) (hlb : Continuous lb)
    (heq : ∀ x : Set.Icc (-X) X, x.1 = -X → φ x = lb (-X)) :
    Continuous (truncExtend X φ lb) := by
  have hX' : -X ≤ X := by linarith
  let clamp : ℝ → Set.Icc (-X) X := fun ξ ↦
    ⟨max (-X) (min ξ X), ⟨le_max_left _ _, max_le hX' (min_le_right _ _)⟩⟩
  have hclamp : Continuous clamp :=
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  have hfun :
      truncExtend X φ lb = fun ξ ↦ if ξ ≤ -X then lb ξ else φ (clamp ξ) := by
    ext ξ
    by_cases hle : ξ ≤ -X
    · simp [truncExtend_of_le_neg X φ lb hle, hle]
    · have hgt : -X < ξ := lt_of_not_ge hle
      by_cases hleX : ξ ≤ X
      · have hmem : ξ ∈ Set.Icc (-X) X := ⟨hgt.le, hleX⟩
        rw [truncExtend_of_mem_Icc X φ lb heq hmem]
        simp only [hle, ↓reduceIte]
        congr 1
        apply Subtype.ext
        simp [clamp, min_eq_left hleX, max_eq_right hgt.le]
      · have hgtX : X < ξ := lt_of_not_ge hleX
        rw [truncExtend_of_ge X hX φ lb hgtX.le]
        simp only [hle, ↓reduceIte]
        congr 1
        apply Subtype.ext
        simp [clamp, min_eq_right hgtX.le, max_eq_right hX']
  rw [hfun]
  refine Continuous.if_le hlb (hφ.comp hclamp) continuous_id continuous_const ?_
  intro ξ hξ
  have hc : clamp ξ = ⟨-X, ⟨le_rfl, hX'⟩⟩ := by
    apply Subtype.ext
    simp [clamp, hξ, min_eq_left hX']
  rw [hc, hξ]
  exact (heq ⟨-X, ⟨le_rfl, hX'⟩⟩ rfl).symm

/-- Nonexpansiveness of `truncExtend X · lb` with respect to the uniform norm on `[-X, X]`. -/
theorem abs_truncExtend_sub_le {X : ℝ} (hX : 0 < X) {φ₁ φ₂ : Set.Icc (-X) X → ℝ}
    (lb : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ x : Set.Icc (-X) X, |φ₁ x - φ₂ x| ≤ M)
    (ξ : ℝ) :
    |truncExtend X φ₁ lb ξ - truncExtend X φ₂ lb ξ| ≤ M := by
  by_cases hle : ξ ≤ -X
  · simp [truncExtend_of_le_neg X _ lb hle, hM]
  · have hgt : -X < ξ := lt_of_not_ge hle
    by_cases hleX : ξ ≤ X
    · simp only [truncExtend, hle, ↓reduceDIte, hleX]
      exact hbd ⟨ξ, ⟨hgt.le, hleX⟩⟩
    · have hgtX : X < ξ := lt_of_not_ge hleX
      rw [truncExtend_of_ge X hX φ₁ lb hgtX.le, truncExtend_of_ge X hX φ₂ lb hgtX.le]
      exact hbd ⟨X, ⟨by linarith, le_rfl⟩⟩

/-- Susceptible global extension `φ̂` of `u ∈ C([-X, X], ℝ²)`. -/
noncomputable def truncExtendS (P : SIRWaveParams) (ε₁ M₁ X : ℝ)
    (u : C(Set.Icc (-X) X, ℝ × ℝ)) (ξ : ℝ) : ℝ :=
  truncExtend X (fun x ↦ (u x).1) (lowerS P ε₁ M₁) ξ

lemma truncExtendS_def (P : SIRWaveParams) (ε₁ M₁ X : ℝ) (u : C(Set.Icc (-X) X, ℝ × ℝ)) :
    truncExtendS P ε₁ M₁ X u = truncExtend X (fun x ↦ (u x).1) (lowerS P ε₁ M₁) :=
  rfl

lemma truncExtendS_apply (P : SIRWaveParams) (ε₁ M₁ X : ℝ)
    (u : C(Set.Icc (-X) X, ℝ × ℝ)) (ξ : ℝ) :
    truncExtendS P ε₁ M₁ X u ξ = truncExtend X (fun x ↦ (u x).1) (lowerS P ε₁ M₁) ξ :=
  rfl

/-- Infected global extension `ψ̂` of `u ∈ C([-X, X], ℝ²)`. -/
noncomputable def truncExtendI (lam₁ ε₂ M₂ X : ℝ)
    (u : C(Set.Icc (-X) X, ℝ × ℝ)) (ξ : ℝ) : ℝ :=
  truncExtend X (fun x ↦ (u x).2) (lowerI lam₁ ε₂ M₂) ξ

lemma truncExtendI_def (lam₁ ε₂ M₂ X : ℝ) (u : C(Set.Icc (-X) X, ℝ × ℝ)) :
    truncExtendI lam₁ ε₂ M₂ X u = truncExtend X (fun x ↦ (u x).2) (lowerI lam₁ ε₂ M₂) :=
  rfl

lemma truncExtendI_apply (lam₁ ε₂ M₂ X : ℝ)
    (u : C(Set.Icc (-X) X, ℝ × ℝ)) (ξ : ℝ) :
    truncExtendI lam₁ ε₂ M₂ X u ξ = truncExtend X (fun x ↦ (u x).2) (lowerI lam₁ ε₂ M₂) ξ :=
  rfl

theorem continuous_truncExtendS {P : SIRWaveParams} {θ c X : ℝ}
    {cfg : SubSuperConfig P θ c} (hX : truncThreshold cfg < X)
    {u : C(Set.Icc (-X) X, ℝ × ℝ)} (hu : u ∈ truncWaveSet P θ c cfg X) :
    Continuous (truncExtendS P cfg.ε₁ cfg.M₁ X u) :=
  continuous_truncExtend (truncThreshold_lt_properties hX).1
    (continuous_fst.comp u.continuous) (continuous_lowerS P cfg.ε₁ cfg.M₁)
    fun x hx ↦ (hu.2 x hx).1

theorem continuous_truncExtendI {P : SIRWaveParams} {θ c X : ℝ}
    {cfg : SubSuperConfig P θ c} (hX : truncThreshold cfg < X)
    {u : C(Set.Icc (-X) X, ℝ × ℝ)} (hu : u ∈ truncWaveSet P θ c cfg X) :
    Continuous (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u) :=
  continuous_truncExtend (truncThreshold_lt_properties hX).1
    (continuous_snd.comp u.continuous) (continuous_lowerI _ cfg.ε₂ cfg.M₂)
    fun x hx ↦ (hu.2 x hx).2

theorem truncExtendS_bounds {P : SIRWaveParams} {θ c X : ℝ}
    {cfg : SubSuperConfig P θ c} (hX : truncThreshold cfg < X)
    {u : C(Set.Icc (-X) X, ℝ × ℝ)} (hu : u ∈ truncWaveSet P θ c cfg X) (ξ : ℝ) :
    lowerS P cfg.ε₁ cfg.M₁ ξ ≤ truncExtendS P cfg.ε₁ cfg.M₁ X u ξ ∧
      truncExtendS P cfg.ε₁ cfg.M₁ X u ξ ≤ upperS P ξ := by
  obtain ⟨hXpos, _, hc1, _, _⟩ := truncThreshold_lt_properties hX
  by_cases hle : ξ ≤ -X
  · rw [truncExtendS, truncExtend_of_le_neg X _ _ hle]
    exact ⟨le_rfl, cfg.lowerS_le_upperS ξ⟩
  · have hgt : -X < ξ := lt_of_not_ge hle
    by_cases hleX : ξ ≤ X
    · have hmem : ξ ∈ Set.Icc (-X) X := ⟨hgt.le, hleX⟩
      rw [truncExtendS, truncExtend_of_mem_Icc X _ _ (fun x hx ↦ (hu.2 x hx).1) hmem]
      exact ⟨(hu.1 ⟨ξ, hmem⟩).1, (hu.1 ⟨ξ, hmem⟩).2.1⟩
    · have hgtX : X < ξ := lt_of_not_ge hleX
      rw [truncExtendS, truncExtend_of_ge X hXpos _ _ hgtX.le]
      have hXmem : X ∈ Set.Icc (-X) X := ⟨by linarith, le_rfl⟩
      have hbd := hu.1 ⟨X, hXmem⟩
      rw [lowerS_of_gt_cornerSLow P cfg.hε₁_pos (zero_lt_one.trans cfg.hM₁_gt_one)
        (hc1.trans hgtX)]
      exact ⟨(lowerS_nonneg P cfg.ε₁ cfg.M₁ X).trans hbd.1, by simpa using hbd.2.1⟩

theorem truncExtendI_bounds {P : SIRWaveParams} {θ c X : ℝ}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c)
    {cfg : SubSuperConfig P θ c} (hX : truncThreshold cfg < X)
    {u : C(Set.Icc (-X) X, ℝ × ℝ)} (hu : u ∈ truncWaveSet P θ c cfg X) (ξ : ℝ) :
    lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ ξ ≤
        truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u ξ ∧
      truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u ξ ≤
        upperI (subRootLambda₁ P θ c) cfg.I₀ ξ := by
  obtain ⟨hXpos, _, _, _, hc2⟩ := truncThreshold_lt_properties hX
  have hlam₁ : 0 < subRootLambda₁ P θ c := subRootLambda₁_pos hR hc
  by_cases hle : ξ ≤ -X
  · rw [truncExtendI, truncExtend_of_le_neg X _ _ hle]
    exact ⟨le_rfl, cfg.lowerI_le_upperI ξ⟩
  · have hgt : -X < ξ := lt_of_not_ge hle
    by_cases hleX : ξ ≤ X
    · have hmem : ξ ∈ Set.Icc (-X) X := ⟨hgt.le, hleX⟩
      rw [truncExtendI, truncExtend_of_mem_Icc X _ _ (fun x hx ↦ (hu.2 x hx).2) hmem]
      exact ⟨(hu.1 ⟨ξ, hmem⟩).2.2.1, (hu.1 ⟨ξ, hmem⟩).2.2.2⟩
    · have hgtX : X < ξ := lt_of_not_ge hleX
      rw [truncExtendI, truncExtend_of_ge X hXpos _ _ hgtX.le]
      have hXmem : X ∈ Set.Icc (-X) X := ⟨by linarith, le_rfl⟩
      have hbd := hu.1 ⟨X, hXmem⟩
      rw [lowerI_of_gt_cornerILow cfg.hε₂_pos (zero_lt_one.trans cfg.hM₂_gt_one)
        (hc2.trans hgtX)]
      refine ⟨(lowerI_nonneg _ cfg.ε₂ cfg.M₂ X).trans hbd.2.2.1, ?_⟩
      refine hbd.2.2.2.trans ?_
      simp only [upperI_apply]
      exact min_le_min (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgtX.le hlam₁.le)) le_rfl

/-! ### 2. Repaired truncated differential operators and integral operator `𝒫` -/

/-- Linear damping rate `4 d₁ + μ₁ + β / α` for the repaired susceptible truncated equation. -/
noncomputable def truncRate₁ (P : SIRWaveParams) : ℝ :=
  4 * P.d₁ + P.μ₁ + P.β / P.α

lemma truncRate₁_def (P : SIRWaveParams) :
    truncRate₁ P = 4 * P.d₁ + P.μ₁ + P.β / P.α :=
  rfl

theorem truncRate₁_pos (P : SIRWaveParams) : 0 < truncRate₁ P := by
  have hd₁ := P.hd₁; have hμ₁ := P.hμ₁; have hβ := P.hβ; have hα := P.hα
  rw [truncRate₁_def]; positivity

/-- Linear damping rate `4 d₂ + μ₂` for the infected truncated equation. -/
noncomputable def truncRate₂ (P : SIRWaveParams) : ℝ :=
  4 * P.d₂ + P.μ₂

lemma truncRate₂_def (P : SIRWaveParams) :
    truncRate₂ P = 4 * P.d₂ + P.μ₂ :=
  rfl

theorem truncRate₂_pos (P : SIRWaveParams) : 0 < truncRate₂ P := by
  have hd₂ := P.hd₂; have hμ₂ := P.hμ₂
  rw [truncRate₂_def]; positivity

/-- Repaired right-hand side `H₁` using the independent linear damping constant `γ₁ = β / α`
applied to the extended profiles `(φ, ψ) : ℝ → ℝ`. -/
noncomputable def truncH₁ (P : SIRWaveParams) (θ : ℝ) (φ ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  P.d₁ * (φ (ξ + Real.sin θ) + φ (ξ - Real.sin θ) + φ (ξ + Real.cos θ) + φ (ξ - Real.cos θ)) +
    P.Λ - sirIncidence P (φ ξ) (ψ ξ) + (P.β / P.α) * φ ξ

lemma truncH₁_def (P : SIRWaveParams) (θ : ℝ) (φ ψ : ℝ → ℝ) :
    truncH₁ P θ φ ψ = fun ξ ↦
      P.d₁ * (φ (ξ + Real.sin θ) + φ (ξ - Real.sin θ) + φ (ξ + Real.cos θ) +
        φ (ξ - Real.cos θ)) + P.Λ - sirIncidence P (φ ξ) (ψ ξ) + (P.β / P.α) * φ ξ :=
  rfl

@[simp, grind =]
lemma truncH₁_apply (P : SIRWaveParams) (θ : ℝ) (φ ψ : ℝ → ℝ) (ξ : ℝ) :
    truncH₁ P θ φ ψ ξ =
      P.d₁ * (φ (ξ + Real.sin θ) + φ (ξ - Real.sin θ) + φ (ξ + Real.cos θ) +
        φ (ξ - Real.cos θ)) + P.Λ - sirIncidence P (φ ξ) (ψ ξ) + (P.β / P.α) * φ ξ :=
  rfl

/-- Repaired right-hand side `H₂` including all four directional lattice shifts applied to the
extended profiles `(φ, ψ) : ℝ → ℝ`. -/
noncomputable def truncH₂ (P : SIRWaveParams) (θ : ℝ) (φ ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  P.d₂ * (ψ (ξ + Real.sin θ) + ψ (ξ - Real.sin θ) + ψ (ξ + Real.cos θ) + ψ (ξ - Real.cos θ)) +
    sirIncidence P (φ ξ) (ψ ξ)

lemma truncH₂_def (P : SIRWaveParams) (θ : ℝ) (φ ψ : ℝ → ℝ) :
    truncH₂ P θ φ ψ = fun ξ ↦
      P.d₂ * (ψ (ξ + Real.sin θ) + ψ (ξ - Real.sin θ) + ψ (ξ + Real.cos θ) +
        ψ (ξ - Real.cos θ)) + sirIncidence P (φ ξ) (ψ ξ) :=
  rfl

@[simp, grind =]
lemma truncH₂_apply (P : SIRWaveParams) (θ : ℝ) (φ ψ : ℝ → ℝ) (ξ : ℝ) :
    truncH₂ P θ φ ψ ξ =
      P.d₂ * (ψ (ξ + Real.sin θ) + ψ (ξ - Real.sin θ) + ψ (ξ + Real.cos θ) +
        ψ (ξ - Real.cos θ)) + sirIncidence P (φ ξ) (ψ ξ) :=
  rfl

/-- Algebraic rewrite of `truncH₁ P θ φ ψ ξ - truncRate₁ P * φ ξ` into `waveShiftOp`. -/
theorem truncH₁_sub_truncRate₁_mul (P : SIRWaveParams) (θ : ℝ) (φ ψ : ℝ → ℝ) (ξ : ℝ) :
    truncH₁ P θ φ ψ ξ - truncRate₁ P * φ ξ =
      P.d₁ * waveShiftOp θ φ ξ + P.Λ - sirIncidence P (φ ξ) (ψ ξ) - P.μ₁ * φ ξ := by
  simp only [truncH₁_apply, truncRate₁_def, waveShiftOp_apply]
  ring

/-- Algebraic rewrite of `truncH₂ P θ φ ψ ξ - truncRate₂ P * ψ ξ` into `waveShiftOp`. -/
theorem truncH₂_sub_truncRate₂_mul (P : SIRWaveParams) (θ : ℝ) (φ ψ : ℝ → ℝ) (ξ : ℝ) :
    truncH₂ P θ φ ψ ξ - truncRate₂ P * ψ ξ =
      P.d₂ * waveShiftOp θ ψ ξ + sirIncidence P (φ ξ) (ψ ξ) - P.μ₂ * ψ ξ := by
  simp only [truncH₂_apply, truncRate₂_def, waveShiftOp_apply]
  ring

/-- Monotonicity of `truncH₁` in `φ` (increasing) and `ψ` (antimonotone) for `φ ≥ 0, ψ ≥ 0`. -/
theorem truncH₁_le_of_le (P : SIRWaveParams) (θ : ℝ) {φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} {ξ : ℝ}
    (hφ : ∀ η, φ₁ η ≤ φ₂ η) (hφ₂_nonneg : 0 ≤ φ₂ ξ) (hψ₁_nonneg : 0 ≤ ψ₁ ξ)
    (hψ₂_nonneg : 0 ≤ ψ₂ ξ) (hψ : ψ₂ ξ ≤ ψ₁ ξ) :
    truncH₁ P θ φ₁ ψ₁ ξ ≤ truncH₁ P θ φ₂ ψ₂ ξ := by
  simp only [truncH₁_apply]
  have hd :
      P.d₁ * (φ₁ (ξ + Real.sin θ) + φ₁ (ξ - Real.sin θ) + φ₁ (ξ + Real.cos θ) +
          φ₁ (ξ - Real.cos θ)) ≤
        P.d₁ * (φ₂ (ξ + Real.sin θ) + φ₂ (ξ - Real.sin θ) + φ₂ (ξ + Real.cos θ) +
          φ₂ (ξ - Real.cos θ)) := by
    refine mul_le_mul_of_nonneg_left ?_ P.hd₁.le
    linarith [hφ (ξ + Real.sin θ), hφ (ξ - Real.sin θ), hφ (ξ + Real.cos θ),
      hφ (ξ - Real.cos θ)]
  have hinc_ψ : sirIncidence P (φ₂ ξ) (ψ₂ ξ) ≤ sirIncidence P (φ₂ ξ) (ψ₁ ξ) :=
    sirIncidence_mono_right P hφ₂_nonneg hψ₂_nonneg hψ
  have hcoeff : 0 ≤ P.β / P.α - P.β * ψ₁ ξ / (1 + P.α * ψ₁ ξ) := by
    have hc := sirIncidence_le_div_α P zero_le_one hψ₁_nonneg
    rw [sirIncidence_apply, mul_one] at hc
    linarith
  have hphi_lin :
      (P.β / P.α) * φ₁ ξ - sirIncidence P (φ₁ ξ) (ψ₁ ξ) ≤
        (P.β / P.α) * φ₂ ξ - sirIncidence P (φ₂ ξ) (ψ₁ ξ) := by
    have hid₁ : (P.β / P.α) * φ₁ ξ - sirIncidence P (φ₁ ξ) (ψ₁ ξ) =
        (P.β / P.α - P.β * ψ₁ ξ / (1 + P.α * ψ₁ ξ)) * φ₁ ξ := by
      simp only [sirIncidence_apply]; ring
    have hid₂ : (P.β / P.α) * φ₂ ξ - sirIncidence P (φ₂ ξ) (ψ₁ ξ) =
        (P.β / P.α - P.β * ψ₁ ξ / (1 + P.α * ψ₁ ξ)) * φ₂ ξ := by
      simp only [sirIncidence_apply]; ring
    rw [hid₁, hid₂]
    exact mul_le_mul_of_nonneg_left (hφ ξ) hcoeff
  linarith

/-- Monotonicity of `truncH₂` in both `φ` and `ψ` on the nonnegative orthant. -/
theorem truncH₂_le_of_le (P : SIRWaveParams) (θ : ℝ) {φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ} {ξ : ℝ}
    (hφ₁_nonneg : 0 ≤ φ₁ ξ) (hφ : φ₁ ξ ≤ φ₂ ξ)
    (hψ₁_nonneg : 0 ≤ ψ₁ ξ) (hψ : ∀ η, ψ₁ η ≤ ψ₂ η) :
    truncH₂ P θ φ₁ ψ₁ ξ ≤ truncH₂ P θ φ₂ ψ₂ ξ := by
  simp only [truncH₂_apply]
  have hd :
      P.d₂ * (ψ₁ (ξ + Real.sin θ) + ψ₁ (ξ - Real.sin θ) + ψ₁ (ξ + Real.cos θ) +
          ψ₁ (ξ - Real.cos θ)) ≤
        P.d₂ * (ψ₂ (ξ + Real.sin θ) + ψ₂ (ξ - Real.sin θ) + ψ₂ (ξ + Real.cos θ) +
          ψ₂ (ξ - Real.cos θ)) := by
    refine mul_le_mul_of_nonneg_left ?_ P.hd₂.le
    linarith [hψ (ξ + Real.sin θ), hψ (ξ - Real.sin θ), hψ (ξ + Real.cos θ),
      hψ (ξ - Real.cos θ)]
  have hinc₁ : sirIncidence P (φ₁ ξ) (ψ₁ ξ) ≤ sirIncidence P (φ₂ ξ) (ψ₁ ξ) :=
    sirIncidence_mono_left P hφ hψ₁_nonneg
  have hinc₂ : sirIncidence P (φ₂ ξ) (ψ₁ ξ) ≤ sirIncidence P (φ₂ ξ) (ψ₂ ξ) :=
    sirIncidence_mono_right P (hφ₁_nonneg.trans hφ) hψ₁_nonneg (hψ ξ)
  linarith

/-- Continuity of `truncH₁ P θ φ ψ` when `φ, ψ` are continuous and `1 + α ψ ≠ 0`. -/
theorem continuous_truncH₁ (P : SIRWaveParams) (θ : ℝ) {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hden : ∀ ξ, 1 + P.α * ψ ξ ≠ 0) :
    Continuous (truncH₁ P θ φ ψ) := by
  rw [truncH₁_def]
  have hs := (((hφ.comp (continuous_id.add (continuous_const (y := Real.sin θ)))).add
    (hφ.comp (continuous_id.sub (continuous_const (y := Real.sin θ))))).add
    (hφ.comp (continuous_id.add (continuous_const (y := Real.cos θ))))).add
    (hφ.comp (continuous_id.sub (continuous_const (y := Real.cos θ))))
  exact ((((continuous_const.mul hs).add continuous_const).sub
    (continuous_sirIncidence P hφ hψ hden)).add (continuous_const.mul hφ))

/-- Continuity of `truncH₂ P θ φ ψ` when `φ, ψ` are continuous and `1 + α ψ ≠ 0`. -/
theorem continuous_truncH₂ (P : SIRWaveParams) (θ : ℝ) {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hden : ∀ ξ, 1 + P.α * ψ ξ ≠ 0) :
    Continuous (truncH₂ P θ φ ψ) := by
  rw [truncH₂_def]
  have hs := (((hψ.comp (continuous_id.add (continuous_const (y := Real.sin θ)))).add
    (hψ.comp (continuous_id.sub (continuous_const (y := Real.sin θ))))).add
    (hψ.comp (continuous_id.add (continuous_const (y := Real.cos θ))))).add
    (hψ.comp (continuous_id.sub (continuous_const (y := Real.cos θ))))
  exact (continuous_const.mul hs).add (continuous_sirIncidence P hφ hψ hden)

/-- Explicit variation-of-constants integral operator `𝒫₁` defining `S_X` on `ℝ` for the
repaired truncated ODE. -/
noncomputable def truncOpFun₁ (P : SIRWaveParams) (θ c : ℝ)
    (cfg : SubSuperConfig P θ c) (X : ℝ) (φ ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Real.exp (-(truncRate₁ P / c) * (ξ + X)) * lowerS P cfg.ε₁ cfg.M₁ (-X) +
    Real.exp (-(truncRate₁ P / c) * ξ) / c *
      ∫ τ in (-X)..ξ, Real.exp ((truncRate₁ P / c) * τ) * truncH₁ P θ φ ψ τ

/-- Explicit variation-of-constants integral operator `𝒫₂` defining `I_X` on `ℝ` for the
repaired truncated ODE. -/
noncomputable def truncOpFun₂ (P : SIRWaveParams) (θ c : ℝ)
    (cfg : SubSuperConfig P θ c) (X : ℝ) (φ ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Real.exp (-(truncRate₂ P / c) * (ξ + X)) *
      lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ (-X) +
    Real.exp (-(truncRate₂ P / c) * ξ) / c *
      ∫ τ in (-X)..ξ, Real.exp ((truncRate₂ P / c) * τ) * truncH₂ P θ φ ψ τ

lemma truncOpFun₁_neg (P : SIRWaveParams) (θ c : ℝ) (cfg : SubSuperConfig P θ c) (X : ℝ)
    (φ ψ : ℝ → ℝ) :
    truncOpFun₁ P θ c cfg X φ ψ (-X) = lowerS P cfg.ε₁ cfg.M₁ (-X) := by
  simp [truncOpFun₁]

lemma truncOpFun₂_neg (P : SIRWaveParams) (θ c : ℝ) (cfg : SubSuperConfig P θ c) (X : ℝ)
    (φ ψ : ℝ → ℝ) :
    truncOpFun₂ P θ c cfg X φ ψ (-X) =
      lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ (-X) := by
  simp [truncOpFun₂]

private lemma hasDerivAt_exp_const_mul_add (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (a * (t + b))) (a * Real.exp (a * (x + b))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * (t + b)) a x := by
    have h0 : HasDerivAt (fun t : ℝ ↦ a * (t + b)) (a * 1) x :=
      ((hasDerivAt_id x).add_const b).const_mul a
    rwa [mul_one] at h0
  exact mul_comm (Real.exp (a * (x + b))) a ▸ hlin.exp

private lemma hasDerivAt_varConst_aux (r c s₀ X : ℝ) (_hc : c ≠ 0) {H : ℝ → ℝ}
    (hH : Continuous H) (ξ : ℝ) :
    HasDerivAt
      (fun η ↦ Real.exp (-(r / c) * (η + X)) * s₀ +
        Real.exp (-(r / c) * η) / c * (∫ τ in (-X)..η, Real.exp ((r / c) * τ) * H τ))
      ((H ξ - r * (Real.exp (-(r / c) * (ξ + X)) * s₀ +
        Real.exp (-(r / c) * ξ) / c *
          (∫ τ in (-X)..ξ, Real.exp ((r / c) * τ) * H τ))) / c) ξ := by
  have hint_cont : Continuous (fun τ ↦ Real.exp ((r / c) * τ) * H τ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hH
  have hF : HasDerivAt (fun η ↦ ∫ τ in (-X)..η, Real.exp ((r / c) * τ) * H τ)
      (Real.exp ((r / c) * ξ) * H ξ) ξ :=
    intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable (-X) ξ)
      (hint_cont.stronglyMeasurableAtFilter volume (𝓝 ξ)) hint_cont.continuousAt
  have hexp₁ := hasDerivAt_exp_const_mul_add (-(r / c)) X ξ
  have hexp₂ : HasDerivAt (fun η ↦ Real.exp (-(r / c) * η) / c)
      (-(r / c) * Real.exp (-(r / c) * ξ) / c) ξ := by
    have h0 := (hasDerivAt_exp_const_mul_add (-(r / c)) 0 ξ).div_const c
    simpa only [add_zero] using h0
  have hprod := (hexp₁.mul_const s₀).add (hexp₂.mul hF)
  have hcancel : Real.exp (-(r / c) * ξ) * Real.exp ((r / c) * ξ) = 1 := by
    rw [← Real.exp_add]
    have hzero : -(r / c) * ξ + r / c * ξ = 0 := by ring
    rw [hzero, Real.exp_zero]
  have hderiv_eq :
      -(r / c) * Real.exp (-(r / c) * (ξ + X)) * s₀ +
          (-(r / c) * Real.exp (-(r / c) * ξ) / c *
              (∫ τ in (-X)..ξ, Real.exp ((r / c) * τ) * H τ) +
            Real.exp (-(r / c) * ξ) / c * (Real.exp ((r / c) * ξ) * H ξ)) =
        (H ξ - r * (Real.exp (-(r / c) * (ξ + X)) * s₀ +
          Real.exp (-(r / c) * ξ) / c *
            (∫ τ in (-X)..ξ, Real.exp ((r / c) * τ) * H τ))) / c := by
    rw [show Real.exp (-(r / c) * ξ) / c * (Real.exp ((r / c) * ξ) * H ξ) =
        (Real.exp (-(r / c) * ξ) * Real.exp ((r / c) * ξ)) * H ξ / c by ring,
      hcancel, one_mul]
    ring
  convert hprod using 1
  exact hderiv_eq.symm

/-- Pointwise derivative of `truncOpFun₁` everywhere on `ℝ`. -/
theorem hasDerivAt_truncOpFun₁ (P : SIRWaveParams) (θ : ℝ) {c : ℝ} (hc : c ≠ 0)
    (cfg : SubSuperConfig P θ c) (X : ℝ) {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hden : ∀ ξ, 1 + P.α * ψ ξ ≠ 0) (ξ : ℝ) :
    HasDerivAt (truncOpFun₁ P θ c cfg X φ ψ)
      ((truncH₁ P θ φ ψ ξ - truncRate₁ P * truncOpFun₁ P θ c cfg X φ ψ ξ) / c) ξ :=
  hasDerivAt_varConst_aux (truncRate₁ P) c (lowerS P cfg.ε₁ cfg.M₁ (-X)) X hc
    (continuous_truncH₁ P θ hφ hψ hden) ξ

/-- Pointwise derivative of `truncOpFun₂` everywhere on `ℝ`. -/
theorem hasDerivAt_truncOpFun₂ (P : SIRWaveParams) (θ : ℝ) {c : ℝ} (hc : c ≠ 0)
    (cfg : SubSuperConfig P θ c) (X : ℝ) {φ ψ : ℝ → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hden : ∀ ξ, 1 + P.α * ψ ξ ≠ 0) (ξ : ℝ) :
    HasDerivAt (truncOpFun₂ P θ c cfg X φ ψ)
      ((truncH₂ P θ φ ψ ξ - truncRate₂ P * truncOpFun₂ P θ c cfg X φ ψ ξ) / c) ξ :=
  hasDerivAt_varConst_aux (truncRate₂ P) c
    (lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ (-X)) X hc
    (continuous_truncH₂ P θ hφ hψ hden) ξ

private lemma measurable_truncExtend (X : ℝ) {φ : Set.Icc (-X) X → ℝ} {lb : ℝ → ℝ}
    (hφ : Continuous φ) (hlb : Continuous lb) : Measurable (truncExtend X φ lb) := by
  by_cases hX : -X ≤ X
  · let clamp : ℝ → Set.Icc (-X) X := fun ξ ↦
      ⟨max (-X) (min ξ X), ⟨le_max_left _ _, max_le hX (min_le_right _ _)⟩⟩
    have hclamp : Continuous clamp :=
      (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
    have hfun : truncExtend X φ lb = fun ξ ↦ if ξ ≤ -X then lb ξ else φ (clamp ξ) := by
      ext ξ
      by_cases hle : ξ ≤ -X
      · simp [truncExtend_of_le_neg X φ lb hle, hle]
      · have hgt : -X < ξ := lt_of_not_ge hle
        by_cases hleX : ξ ≤ X
        · simp only [truncExtend, hle, ↓reduceDIte, hleX]
          congr 1
          apply Subtype.ext
          simp [clamp, min_eq_left hleX, max_eq_right hgt.le]
        · have hgtX : X < ξ := lt_of_not_ge hleX
          simp only [truncExtend, hle, ↓reduceDIte, hleX, hX]
          congr 1
          apply Subtype.ext
          simp [clamp, min_eq_right hgtX.le, max_eq_right hX]
    rw [hfun]
    exact Measurable.ite measurableSet_Iic hlb.measurable (hφ.comp hclamp).measurable
  · have hfun : truncExtend X φ lb = lb := by
      ext ξ
      by_cases hle : ξ ≤ -X
      · simp [truncExtend_of_le_neg X φ lb hle]
      · have hgt : -X < ξ := lt_of_not_ge hle
        have hnot : ¬ ξ ≤ X := fun hleX ↦ hX (hgt.le.trans hleX)
        simp [truncExtend, hle, hnot, hX]
    rw [hfun]
    exact hlb.measurable

private lemma exists_bound_truncExtend (X a b : ℝ) {φ : Set.Icc (-X) X → ℝ} {lb : ℝ → ℝ}
    (hφ : Continuous φ) (hlb : Continuous lb) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ ∈ Set.uIcc a b, |truncExtend X φ lb ξ| ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hlb.continuousOn (s := Set.uIcc a b))
  by_cases hX : -X ≤ X
  · have hcφ : ContinuousOn (fun ξ : ℝ ↦ if h : ξ ∈ Set.Icc (-X) X then φ ⟨ξ, h⟩ else 0)
        (Set.Icc (-X) X) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hφ.congr fun x ↦ by simp [Set.domRestrict]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcφ
    refine ⟨max 0 (max B C), le_max_left _ _, fun ξ hξ ↦ ?_⟩
    by_cases hle : ξ ≤ -X
    · rw [truncExtend_of_le_neg X φ lb hle]
      exact (hB ξ hξ).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hgt : -X < ξ := lt_of_not_ge hle
      by_cases hleX : ξ ≤ X
      · have hmem : ξ ∈ Set.Icc (-X) X := ⟨hgt.le, hleX⟩
        have hsub : truncExtend X φ lb ξ = φ ⟨ξ, hmem⟩ := by
          simp [truncExtend, hle, hleX]
        rw [hsub]
        have hC' := hC ξ hmem
        simp only [hmem, ↓reduceDIte, Real.norm_eq_abs] at hC'
        exact hC'.trans ((le_max_right _ _).trans (le_max_right _ _))
      · have hmem : X ∈ Set.Icc (-X) X := ⟨hX, le_rfl⟩
        have hsub : truncExtend X φ lb ξ = φ ⟨X, hmem⟩ := by
          simp [truncExtend, hle, hleX, hX]
        rw [hsub]
        have hC' := hC X hmem
        simp only [hmem, ↓reduceDIte, Real.norm_eq_abs] at hC'
        exact hC'.trans ((le_max_right _ _).trans (le_max_right _ _))
  · refine ⟨max 0 B, le_max_left _ _, fun ξ hξ ↦ ?_⟩
    have hfun : truncExtend X φ lb ξ = lb ξ := by
      by_cases hle : ξ ≤ -X
      · simp [truncExtend_of_le_neg X φ lb hle]
      · have hgt : -X < ξ := lt_of_not_ge hle
        have hnot : ¬ ξ ≤ X := fun hleX ↦ hX (hgt.le.trans hleX)
        simp [truncExtend, hle, hnot, hX]
    rw [hfun]
    exact (hB ξ hξ).trans (le_max_right _ _)

private lemma abs_four_shifts_le {f : ℝ → ℝ} {M θ τ : ℝ}
    (h₁ : |f (τ + Real.sin θ)| ≤ M) (h₂ : |f (τ - Real.sin θ)| ≤ M)
    (h₃ : |f (τ + Real.cos θ)| ≤ M) (h₄ : |f (τ - Real.cos θ)| ≤ M) :
    |f (τ + Real.sin θ) + f (τ - Real.sin θ) + f (τ + Real.cos θ) + f (τ - Real.cos θ)| ≤
      4 * M := by
  have t1 : |f (τ + Real.sin θ) + f (τ - Real.sin θ)| ≤ 2 * M :=
    (abs_add_le _ _).trans (by linarith)
  have t2 : |f (τ + Real.cos θ) + f (τ - Real.cos θ)| ≤ 2 * M :=
    (abs_add_le _ _).trans (by linarith)
  have hsum : f (τ + Real.sin θ) + f (τ - Real.sin θ) + f (τ + Real.cos θ) +
      f (τ - Real.cos θ) =
      (f (τ + Real.sin θ) + f (τ - Real.sin θ)) +
        (f (τ + Real.cos θ) + f (τ - Real.cos θ)) := by ring
  rw [hsum]
  exact (abs_add_le _ _).trans (by linarith)

private lemma continuous_varConst_of_measurable_bounded (r c a s₀ : ℝ) {H : ℝ → ℝ}
    (hHm : Measurable H) (hHb : ∀ u v : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Set.uIcc u v, |H τ| ≤ M) :
    Continuous (fun η ↦ Real.exp (-(r / c) * (η - a)) * s₀ +
      Real.exp (-(r / c) * η) / c * ∫ τ in a..η, Real.exp ((r / c) * τ) * H τ) := by
  have hint_all : ∀ x y : ℝ,
      IntervalIntegrable (fun τ ↦ Real.exp ((r / c) * τ) * H τ) volume x y := by
    intro x y
    obtain ⟨M, _, hM⟩ := hHb x y
    have hH_int : IntervalIntegrable H volume x y := by
      refine (intervalIntegrable_const (c := M) (μ := volume) (a := x) (b := y)).mono_fun'
        hHm.aestronglyMeasurable ?_
      exact ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦
        hM τ (Set.Ioc_subset_Icc_self hτ)
    exact hH_int.continuousOn_mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hprim : Continuous (fun η ↦ ∫ τ in a..η, Real.exp ((r / c) * τ) * H τ) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨M, _, hM⟩ := hHb (x₀ - 1) (x₀ + 1)
    obtain ⟨E₀, hE₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        (s := Set.uIcc (x₀ - 1) (x₀ + 1)))
    let E := max 0 E₀
    have hE_nonneg : 0 ≤ E := le_max_left _ _
    have hE : ∀ τ ∈ Set.uIcc (x₀ - 1) (x₀ + 1), |Real.exp ((r / c) * τ)| ≤ E := fun τ hτ ↦
      (hE₀ τ hτ).trans (le_max_right _ _)
    let K := E * M + 1
    have hK_pos : 0 < K := by
      have hx₀_u : x₀ ∈ Set.uIcc (x₀ - 1) (x₀ + 1) := by
        rw [Set.uIcc_of_le (by linarith : x₀ - 1 ≤ x₀ + 1)]
        exact ⟨by linarith, by linarith⟩
      have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM x₀ hx₀_u)
      positivity
    refine ⟨min 1 (ε / K), lt_min one_pos (div_pos hε hK_pos), fun {y} hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hy_lt : |y - x₀| < 1 := hy.trans_le (min_le_left _ _)
    have hy_mem : y ∈ Set.Icc (x₀ - 1) (x₀ + 1) := by
      rw [abs_lt] at hy_lt; exact ⟨by linarith, by linarith⟩
    have hx₀_mem : x₀ ∈ Set.Icc (x₀ - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
    rw [intervalIntegral.integral_interval_sub_left (hint_all a y) (hint_all a x₀)]
    have hbd_int : ∀ τ ∈ Set.uIoc x₀ y, |Real.exp ((r / c) * τ) * H τ| ≤ E * M := by
      intro τ hτ
      have hsub_u : Set.uIcc x₀ y ⊆ Set.uIcc (x₀ - 1) (x₀ + 1) := by
        rw [Set.uIcc_of_le (by linarith : x₀ - 1 ≤ x₀ + 1)]
        exact Set.uIcc_subset_Icc hx₀_mem hy_mem
      have hτ' := hsub_u (Set.Ioc_subset_Icc_self hτ)
      rw [abs_mul]
      exact mul_le_mul (hE τ hτ') (hM τ hτ') (abs_nonneg _) hE_nonneg
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := y)
      (C := E * M) (f := fun τ ↦ Real.exp ((r / c) * τ) * H τ) fun τ hτ ↦ by
        simpa only [Real.norm_eq_abs] using hbd_int τ hτ
    rw [Real.norm_eq_abs] at hnorm
    have hlt_eps : (E * M) * |y - x₀| < ε := by
      calc (E * M) * |y - x₀| ≤ K * |y - x₀| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < K * (ε / K) :=
            mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    exact hnorm.trans_lt hlt_eps
  have hexp_a : Continuous (fun η : ℝ ↦ Real.exp (-(r / c) * (η - a)) * s₀) :=
    (Real.continuous_exp.comp ((continuous_const (y := -(r / c))).mul
      (continuous_id.sub (continuous_const (y := a))))).mul (continuous_const (y := s₀))
  have hexp_b : Continuous (fun η : ℝ ↦ Real.exp (-(r / c) * η) / c) :=
    (Real.continuous_exp.comp ((continuous_const (y := -(r / c))).mul continuous_id)).div_const c
  exact hexp_a.add (hexp_b.mul hprim)

private lemma truncOp_H_measurable_bounded (P : SIRWaveParams) (θ c : ℝ)
    (cfg : SubSuperConfig P θ c) (X : ℝ) (u : C(Set.Icc (-X) X, ℝ × ℝ)) :
    let φ := truncExtendS P cfg.ε₁ cfg.M₁ X u
    let ψ := fun ξ ↦ max 0 (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u ξ)
    (Measurable (truncH₁ P θ φ ψ) ∧
      ∀ a b : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Set.uIcc a b, |truncH₁ P θ φ ψ τ| ≤ M) ∧
    (Measurable (truncH₂ P θ φ ψ) ∧
      ∀ a b : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Set.uIcc a b, |truncH₂ P θ φ ψ τ| ≤ M) := by
  intro φ ψ
  have hφ_cont : Continuous (fun x : Set.Icc (-X) X ↦ (u x).1) := continuous_fst.comp u.continuous
  have hψ_cont : Continuous (fun x : Set.Icc (-X) X ↦ (u x).2) := continuous_snd.comp u.continuous
  have hφ_m : Measurable φ :=
    measurable_truncExtend X hφ_cont (continuous_lowerS P cfg.ε₁ cfg.M₁)
  have hψ_m : Measurable ψ :=
    measurable_const.max (measurable_truncExtend X hψ_cont (continuous_lowerI _ cfg.ε₂ cfg.M₂))
  have hinc_m : Measurable (fun τ ↦ sirIncidence P (φ τ) (ψ τ)) := by
    simp only [sirIncidence_def]
    exact ((measurable_const.mul hφ_m).mul hψ_m).div
      (measurable_const.add (measurable_const.mul hψ_m))
  have hinc_bd : ∀ τ : ℝ, |sirIncidence P (φ τ) (ψ τ)| ≤ (P.β / P.α) * |φ τ| := by
    intro τ
    have hψ_nonneg : 0 ≤ ψ τ := le_max_left _ _
    have hden : 0 < 1 + P.α * ψ τ := P.one_add_α_mul_pos hψ_nonneg
    have hβ := P.hβ; have hα := P.hα
    rw [sirIncidence_apply, abs_div, abs_mul, abs_mul, abs_of_pos hβ, abs_of_nonneg hψ_nonneg,
      abs_of_pos hden, div_le_iff₀ hden]
    have hfrac : P.β * ψ τ ≤ (P.β / P.α) * (1 + P.α * ψ τ) := by
      rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hα.ne']
      linarith [div_pos hβ hα]
    calc P.β * |φ τ| * ψ τ = (P.β * ψ τ) * |φ τ| := by ring
      _ ≤ (P.β / P.α) * (1 + P.α * ψ τ) * |φ τ| :=
          mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
      _ = P.β / P.α * |φ τ| * (1 + P.α * ψ τ) := by ring
  have hshift_mem : ∀ a b τ δ : ℝ, τ ∈ Set.uIcc a b → |δ| ≤ 1 →
      τ + δ ∈ Set.uIcc (min a b - 1) (max a b + 1) := by
    intro a b τ δ hτ hδ
    have hτ' : τ ∈ Set.Icc (min a b) (max a b) := by simpa only [Set.uIcc] using hτ
    rw [abs_le] at hδ
    have hLR : min a b - 1 ≤ max a b + 1 := by linarith [min_le_max (a := a) (b := b)]
    rw [Set.uIcc_of_le hLR]
    exact ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [truncH₁_def]
    have hs := (((hφ_m.comp (measurable_id.add_const (Real.sin θ))).add
      (hφ_m.comp (measurable_id.sub_const (Real.sin θ)))).add
      (hφ_m.comp (measurable_id.add_const (Real.cos θ)))).add
      (hφ_m.comp (measurable_id.sub_const (Real.cos θ)))
    exact (((measurable_const.mul hs).add measurable_const).sub hinc_m).add
      (measurable_const.mul hφ_m)
  · intro a b
    obtain ⟨M, _, hM⟩ := exists_bound_truncExtend X (min a b - 1) (max a b + 1) hφ_cont
      (continuous_lowerS P cfg.ε₁ cfg.M₁)
    refine ⟨4 * P.d₁ * M + P.Λ + 2 * (P.β / P.α) * M, by
      have hd₁ := P.hd₁; have hΛ := P.hΛ; have hβ := P.hβ; have hα := P.hα
      have ha₀ : a ∈ Set.uIcc (min a b - 1) (max a b + 1) := by
        simpa only [add_zero] using hshift_mem a b a 0 Set.left_mem_uIcc (by norm_num)
      have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM a ha₀)
      positivity, fun τ hτ ↦ ?_⟩
    have hM' : ∀ η ∈ Set.uIcc (min a b - 1) (max a b + 1), |φ η| ≤ M := hM
    have hτ0 : τ ∈ Set.uIcc (min a b - 1) (max a b + 1) := by
      simpa only [add_zero] using hshift_mem a b τ 0 hτ (by norm_num)
    have h₀ : |φ τ| ≤ M := hM' τ hτ0
    have hsin_neg : |-Real.sin θ| ≤ 1 := (abs_neg (Real.sin θ)).symm ▸ Real.abs_sin_le_one θ
    have hcos_neg : |-Real.cos θ| ≤ 1 := (abs_neg (Real.cos θ)).symm ▸ Real.abs_cos_le_one θ
    have h₁ : |φ (τ + Real.sin θ)| ≤ M :=
      hM' _ (hshift_mem a b τ (Real.sin θ) hτ (Real.abs_sin_le_one θ))
    have h₂ : |φ (τ - Real.sin θ)| ≤ M := by
      simpa only [sub_eq_add_neg] using hM' _ (hshift_mem a b τ (-Real.sin θ) hτ hsin_neg)
    have h₃ : |φ (τ + Real.cos θ)| ≤ M :=
      hM' _ (hshift_mem a b τ (Real.cos θ) hτ (Real.abs_cos_le_one θ))
    have h₄ : |φ (τ - Real.cos θ)| ≤ M := by
      simpa only [sub_eq_add_neg] using hM' _ (hshift_mem a b τ (-Real.cos θ) hτ hcos_neg)
    have hsum := abs_four_shifts_le h₁ h₂ h₃ h₄
    rw [truncH₁_apply]
    have hd_bd : |P.d₁ * (φ (τ + Real.sin θ) + φ (τ - Real.sin θ) + φ (τ + Real.cos θ) +
        φ (τ - Real.cos θ))| ≤ 4 * P.d₁ * M := by
      rw [abs_mul, abs_of_pos P.hd₁]; nlinarith [P.hd₁]
    have hinc' : |sirIncidence P (φ τ) (ψ τ)| ≤ (P.β / P.α) * M :=
      (hinc_bd τ).trans (mul_le_mul_of_nonneg_left h₀ (div_pos P.hβ P.hα).le)
    have hlin' : |(P.β / P.α) * φ τ| ≤ (P.β / P.α) * M := by
      rw [abs_mul, abs_of_pos (div_pos P.hβ P.hα)]
      exact mul_le_mul_of_nonneg_left h₀ (div_pos P.hβ P.hα).le
    have t1 : |P.d₁ * (φ (τ + Real.sin θ) + φ (τ - Real.sin θ) + φ (τ + Real.cos θ) +
        φ (τ - Real.cos θ)) + P.Λ| ≤ 4 * P.d₁ * M + P.Λ :=
      (abs_add_le _ _).trans (by rw [abs_of_pos P.hΛ]; linarith)
    have t2 : |P.d₁ * (φ (τ + Real.sin θ) + φ (τ - Real.sin θ) + φ (τ + Real.cos θ) +
        φ (τ - Real.cos θ)) + P.Λ - sirIncidence P (φ τ) (ψ τ)| ≤
        4 * P.d₁ * M + P.Λ + (P.β / P.α) * M := (abs_sub _ _).trans (by linarith)
    exact (abs_add_le _ _).trans (by linarith)
  · rw [truncH₂_def]
    have hs := (((hψ_m.comp (measurable_id.add_const (Real.sin θ))).add
      (hψ_m.comp (measurable_id.sub_const (Real.sin θ)))).add
      (hψ_m.comp (measurable_id.add_const (Real.cos θ)))).add
      (hψ_m.comp (measurable_id.sub_const (Real.cos θ)))
    exact (measurable_const.mul hs).add hinc_m
  · intro a b
    obtain ⟨M₁, _, hM₁⟩ := exists_bound_truncExtend X (min a b - 1) (max a b + 1) hφ_cont
      (continuous_lowerS P cfg.ε₁ cfg.M₁)
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_bound_truncExtend X (min a b - 1) (max a b + 1) hψ_cont
      (continuous_lowerI _ cfg.ε₂ cfg.M₂)
    refine ⟨4 * P.d₂ * M₂ + (P.β / P.α) * M₁, by
      have hd₂ := P.hd₂; have hβ := P.hβ; have hα := P.hα; positivity, fun τ hτ ↦ ?_⟩
    have hψ_abs : ∀ η ∈ Set.uIcc (min a b - 1) (max a b + 1), |ψ η| ≤ M₂ := fun η hη ↦ by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le hM₂_nn ((le_abs_self _).trans (hM₂ η hη))
    have hsin_neg : |-Real.sin θ| ≤ 1 := (abs_neg (Real.sin θ)).symm ▸ Real.abs_sin_le_one θ
    have hcos_neg : |-Real.cos θ| ≤ 1 := (abs_neg (Real.cos θ)).symm ▸ Real.abs_cos_le_one θ
    have h₁ : |ψ (τ + Real.sin θ)| ≤ M₂ :=
      hψ_abs _ (hshift_mem a b τ (Real.sin θ) hτ (Real.abs_sin_le_one θ))
    have h₂ : |ψ (τ - Real.sin θ)| ≤ M₂ := by
      simpa only [sub_eq_add_neg] using hψ_abs _ (hshift_mem a b τ (-Real.sin θ) hτ hsin_neg)
    have h₃ : |ψ (τ + Real.cos θ)| ≤ M₂ :=
      hψ_abs _ (hshift_mem a b τ (Real.cos θ) hτ (Real.abs_cos_le_one θ))
    have h₄ : |ψ (τ - Real.cos θ)| ≤ M₂ := by
      simpa only [sub_eq_add_neg] using hψ_abs _ (hshift_mem a b τ (-Real.cos θ) hτ hcos_neg)
    have hsum := abs_four_shifts_le h₁ h₂ h₃ h₄
    have hτ0 : τ ∈ Set.uIcc (min a b - 1) (max a b + 1) := by
      simpa only [add_zero] using hshift_mem a b τ 0 hτ (by norm_num)
    have h₀ : |φ τ| ≤ M₁ := hM₁ τ hτ0
    rw [truncH₂_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos P.hd₂]; nlinarith [P.hd₂]
    · exact (hinc_bd τ).trans (mul_le_mul_of_nonneg_left h₀ (div_pos P.hβ P.hα).le)

/-! ### 3. Bundled operator `𝒫` and self-mapping invariant -/

/-- The repaired truncated fixed-point operator `𝒫 = (𝒫₁, 𝒫₂)` on `C(Set.Icc (-X) X, ℝ × ℝ)`.
To ensure `1 + α ψ ≥ 1 > 0` across the entire ambient space, the extended infected input is
clamped below by `0`; on `truncWaveSet P θ c cfg X` this agrees identically with `truncExtendI`. -/
noncomputable def truncOp (P : SIRWaveParams) (θ c : ℝ) (cfg : SubSuperConfig P θ c) (X : ℝ)
    (u : C(Set.Icc (-X) X, ℝ × ℝ)) : C(Set.Icc (-X) X, ℝ × ℝ) where
  toFun x :=
    let φ := truncExtendS P cfg.ε₁ cfg.M₁ X u
    let ψ := fun ξ ↦ max 0 (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u ξ)
    (truncOpFun₁ P θ c cfg X φ ψ x.1, truncOpFun₂ P θ c cfg X φ ψ x.1)
  continuous_toFun := by
    have hmb := truncOp_H_measurable_bounded P θ c cfg X u
    have hc₁ := continuous_varConst_of_measurable_bounded (truncRate₁ P) c (-X)
      (lowerS P cfg.ε₁ cfg.M₁ (-X)) hmb.1.1 hmb.1.2
    have hc₂ := continuous_varConst_of_measurable_bounded (truncRate₂ P) c (-X)
      (lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ (-X)) hmb.2.1 hmb.2.2
    have h1 : Continuous (fun ξ : ℝ ↦
        truncOpFun₁ P θ c cfg X (truncExtendS P cfg.ε₁ cfg.M₁ X u)
          (fun η ↦ max 0 (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u η)) ξ) := by
      simpa only [truncOpFun₁, sub_neg_eq_add] using hc₁
    have h2 : Continuous (fun ξ : ℝ ↦
        truncOpFun₂ P θ c cfg X (truncExtendS P cfg.ε₁ cfg.M₁ X u)
          (fun η ↦ max 0 (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u η)) ξ) := by
      simpa only [truncOpFun₂, sub_neg_eq_add] using hc₂
    exact (h1.prodMk h2).comp continuous_subtype_val

lemma truncOp_apply_fst_of_mem {P : SIRWaveParams} {θ c X : ℝ} {cfg : SubSuperConfig P θ c}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) (hX : truncThreshold cfg < X)
    {u : C(Set.Icc (-X) X, ℝ × ℝ)} (hu : u ∈ truncWaveSet P θ c cfg X) (x : Set.Icc (-X) X) :
    (truncOp P θ c cfg X u x).1 =
      truncOpFun₁ P θ c cfg X (truncExtendS P cfg.ε₁ cfg.M₁ X u)
        (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u) x.1 := by
  have hclamp :
      (fun η ↦ max 0 (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u η)) =
        truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u := by
    ext η
    exact max_eq_right
      ((lowerI_nonneg _ cfg.ε₂ cfg.M₂ η).trans (truncExtendI_bounds hR hc hX hu η).1)
  change truncOpFun₁ P θ c cfg X _ _ x.1 = _
  rw [hclamp]

lemma truncOp_apply_snd_of_mem {P : SIRWaveParams} {θ c X : ℝ} {cfg : SubSuperConfig P θ c}
    (hR : 1 < P.basicReprodNum) (hc : critWaveSpeed P θ < c) (hX : truncThreshold cfg < X)
    {u : C(Set.Icc (-X) X, ℝ × ℝ)} (hu : u ∈ truncWaveSet P θ c cfg X) (x : Set.Icc (-X) X) :
    (truncOp P θ c cfg X u x).2 =
      truncOpFun₂ P θ c cfg X (truncExtendS P cfg.ε₁ cfg.M₁ X u)
        (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u) x.1 := by
  have hclamp :
      (fun η ↦ max 0 (truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u η)) =
        truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u := by
    ext η
    exact max_eq_right
      ((lowerI_nonneg _ cfg.ε₂ cfg.M₂ η).trans (truncExtendI_bounds hR hc hX hu η).1)
  change truncOpFun₂ P θ c cfg X _ _ x.1 = _
  rw [hclamp]

private lemma varConst_nonneg_of_nonneg (r c s₀ X : ℝ) (hc : 0 < c) (hs₀ : 0 ≤ s₀) {H : ℝ → ℝ}
    (hH_nonneg : ∀ τ, 0 ≤ H τ) {ξ : ℝ} (hξ : -X ≤ ξ) :
    0 ≤ Real.exp (-(r / c) * (ξ + X)) * s₀ +
      Real.exp (-(r / c) * ξ) / c * ∫ τ in (-X)..ξ, Real.exp ((r / c) * τ) * H τ := by
  have hint : 0 ≤ ∫ τ in (-X)..ξ, Real.exp ((r / c) * τ) * H τ :=
    intervalIntegral.integral_nonneg hξ fun τ _ ↦ mul_nonneg (Real.exp_pos _).le (hH_nonneg τ)
  have ht₁ : 0 ≤ Real.exp (-(r / c) * (ξ + X)) * s₀ := mul_nonneg (Real.exp_pos _).le hs₀
  have ht₂ : 0 ≤ Real.exp (-(r / c) * ξ) / c * ∫ τ in (-X)..ξ, Real.exp ((r / c) * τ) * H τ :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le hc.le) hint
  exact add_nonneg ht₁ ht₂

private lemma hasDerivAt_exp_mul_diff (r c : ℝ) {f b : ℝ → ℝ} {f' b' ξ : ℝ}
    (hf : HasDerivAt f f' ξ) (hb : HasDerivAt b b' ξ) :
    HasDerivAt (fun η ↦ Real.exp ((r / c) * η) * (f η - b η))
      (Real.exp ((r / c) * ξ) * ((r / c) * (f ξ - b ξ) + (f' - b'))) ξ := by
  have hexp : HasDerivAt (fun η ↦ Real.exp ((r / c) * η))
      ((r / c) * Real.exp ((r / c) * ξ)) ξ := by
    simpa only [add_zero] using hasDerivAt_exp_const_mul_add (r / c) 0 ξ
  convert hexp.mul (hf.sub hb) using 1
  dsimp only [Pi.sub_apply]
  ring

private lemma four_shifts_nonneg {f : ℝ → ℝ} (hf : ∀ η, 0 ≤ f η) (θ τ : ℝ) :
    0 ≤ f (τ + Real.sin θ) + f (τ - Real.sin θ) + f (τ + Real.cos θ) + f (τ - Real.cos θ) := by
  linarith [hf (τ + Real.sin θ), hf (τ - Real.sin θ), hf (τ + Real.cos θ), hf (τ - Real.cos θ)]

private lemma four_shifts_le_const {f : ℝ → ℝ} {M : ℝ} (hf : ∀ η, f η ≤ M) (θ τ : ℝ) :
    f (τ + Real.sin θ) + f (τ - Real.sin θ) + f (τ + Real.cos θ) + f (τ - Real.cos θ) ≤
      4 * M := by
  linarith [hf (τ + Real.sin θ), hf (τ - Real.sin θ), hf (τ + Real.cos θ), hf (τ - Real.cos θ)]

/-- Self-mapping lemma: for `1 < ℜ₀`, `c > critWaveSpeed P θ`, and `X > truncThreshold cfg`, the
repaired truncated operator `truncOp` maps `truncWaveSet` into itself. -/
theorem truncOp_mapsTo {P : SIRWaveParams} {θ c : ℝ} (hR : 1 < P.basicReprodNum)
    (hc : critWaveSpeed P θ < c) (cfg : SubSuperConfig P θ c) {X : ℝ}
    (hX : truncThreshold cfg < X) :
    Set.MapsTo (truncOp P θ c cfg X) (truncWaveSet P θ c cfg X) (truncWaveSet P θ c cfg X) := by
  have hc_pos : 0 < c := (critWaveSpeed_pos θ hR).trans hc
  have hlam₁ : 0 < subRootLambda₁ P θ c := subRootLambda₁_pos hR hc
  obtain ⟨_, h𝔅₁_gt, _, h𝔅₂_gt, _⟩ := truncThreshold_lt_properties hX
  intro u hu
  rw [mem_truncWaveSet_iff]
  let φ := truncExtendS P cfg.ε₁ cfg.M₁ X u
  let ψ := truncExtendI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ X u
  have hφ_cont : Continuous φ := continuous_truncExtendS hX hu
  have hψ_cont : Continuous ψ := continuous_truncExtendI hX hu
  have hφ_bd := truncExtendS_bounds hX hu
  have hψ_bd := truncExtendI_bounds hR hc hX hu
  have hφ_nonneg : ∀ ξ, 0 ≤ φ ξ := fun ξ ↦ (lowerS_nonneg P cfg.ε₁ cfg.M₁ ξ).trans (hφ_bd ξ).1
  have hψ_nonneg : ∀ ξ, 0 ≤ ψ ξ := fun ξ ↦ (lowerI_nonneg _ cfg.ε₂ cfg.M₂ ξ).trans (hψ_bd ξ).1
  have hden : ∀ ξ, 1 + P.α * ψ ξ ≠ 0 := fun ξ ↦ (P.one_add_α_mul_pos (hψ_nonneg ξ)).ne'
  let S_X := truncOpFun₁ P θ c cfg X φ ψ
  let I_X := truncOpFun₂ P θ c cfg X φ ψ
  have hS_deriv : ∀ ξ,
      HasDerivAt S_X ((truncH₁ P θ φ ψ ξ - truncRate₁ P * S_X ξ) / c) ξ :=
    hasDerivAt_truncOpFun₁ P θ hc_pos.ne' cfg X hφ_cont hψ_cont hden
  have hI_deriv : ∀ ξ,
      HasDerivAt I_X ((truncH₂ P θ φ ψ ξ - truncRate₂ P * I_X ξ) / c) ξ :=
    hasDerivAt_truncOpFun₂ P θ hc_pos.ne' cfg X hφ_cont hψ_cont hden
  have hS_cont : Continuous S_X :=
    continuous_iff_continuousAt.mpr fun ξ ↦ (hS_deriv ξ).continuousAt
  have hI_cont : Continuous I_X :=
    continuous_iff_continuousAt.mpr fun ξ ↦ (hI_deriv ξ).continuousAt
  have hH₁_nonneg : ∀ τ, 0 ≤ truncH₁ P θ φ ψ τ := fun τ ↦ by
    rw [truncH₁_apply]
    have h₁ := mul_nonneg P.hd₁.le (four_shifts_nonneg hφ_nonneg θ τ)
    have h₂ : 0 ≤ (P.β / P.α) * φ τ - sirIncidence P (φ τ) (ψ τ) := by
      have hceil := sirIncidence_le_div_α P (hφ_nonneg τ) (hψ_nonneg τ)
      linarith [show P.β * φ τ / P.α = (P.β / P.α) * φ τ by ring]
    linarith [P.hΛ]
  have hH₂_nonneg : ∀ τ, 0 ≤ truncH₂ P θ φ ψ τ := fun τ ↦ by
    rw [truncH₂_apply]
    exact add_nonneg (mul_nonneg P.hd₂.le (four_shifts_nonneg hψ_nonneg θ τ))
      (sirIncidence_nonneg P (hφ_nonneg τ) (hψ_nonneg τ))
  have hS_low : ∀ ξ ∈ Set.Icc (-X) X, lowerS P cfg.ε₁ cfg.M₁ ξ ≤ S_X ξ := by
    intro ξ hξ
    by_cases hle : ξ ≤ cornerSLow cfg.ε₁ cfg.M₁
    · let g : ℝ → ℝ := fun η ↦
        Real.exp ((truncRate₁ P / c) * η) * (S_X η - lowerS P cfg.ε₁ cfg.M₁ η)
      have hg_cont : ContinuousOn g (Set.Icc (-X) (cornerSLow cfg.ε₁ cfg.M₁)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hS_cont.sub (continuous_lowerS P cfg.ε₁ cfg.M₁))).continuousOn
      have hg_deriv : ∀ η ∈ interior (Set.Icc (-X) (cornerSLow cfg.ε₁ cfg.M₁)),
          HasDerivAt g
            (Real.exp ((truncRate₁ P / c) * η) / c *
              (truncH₁ P θ φ ψ η - c * deriv (lowerS P cfg.ε₁ cfg.M₁) η -
                truncRate₁ P * lowerS P cfg.ε₁ cfg.M₁ η)) η := by
        intro η hη
        rw [interior_Icc] at hη
        have hS'_eq := hasDerivAt_lowerS_of_lt P cfg.hε₁_pos (zero_lt_one.trans cfg.hM₁_gt_one)
          hη.2
        have hcomb := hasDerivAt_exp_mul_diff (truncRate₁ P) c (hS_deriv η) hS'_eq
        convert hcomb using 1
        rw [hS'_eq.deriv]
        field_simp [hc_pos.ne']
        ring
      have hg_mono : MonotoneOn g (Set.Icc (-X) (cornerSLow cfg.ε₁ cfg.M₁)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hg_cont
          (fun η hη ↦ (hg_deriv η hη).differentiableAt.differentiableWithinAt) fun η hη ↦ ?_
        rw [(hg_deriv η hη).deriv]
        rw [interior_Icc] at hη
        have hIneq := (cfg.lowerS_ineq η hη.2.ne).2
        have hH_ge := truncH₁_le_of_le P θ (fun z ↦ (hφ_bd z).1) (hφ_nonneg η)
          (upperI_nonneg cfg.hI₀_pos.le η) (hψ_nonneg η) (hψ_bd η).2
        have hrew := truncH₁_sub_truncRate₁_mul P θ (lowerS P cfg.ε₁ cfg.M₁)
          (upperI (subRootLambda₁ P θ c) cfg.I₀) η
        exact mul_nonneg (div_nonneg (Real.exp_pos _).le hc_pos.le) (by linarith)
      have h0 : g (-X) = 0 := by simp [g, S_X, truncOpFun₁_neg]
      have hle_g := hg_mono ⟨le_rfl, h𝔅₁_gt.le⟩ ⟨hξ.1, hle⟩ hξ.1
      rw [h0] at hle_g
      linarith [nonneg_of_mul_nonneg_right hle_g (Real.exp_pos _)]
    · rw [lowerS_of_gt_cornerSLow P cfg.hε₁_pos (zero_lt_one.trans cfg.hM₁_gt_one)
        (lt_of_not_ge hle)]
      exact varConst_nonneg_of_nonneg (truncRate₁ P) c (lowerS P cfg.ε₁ cfg.M₁ (-X)) X hc_pos
        (lowerS_nonneg P cfg.ε₁ cfg.M₁ (-X)) hH₁_nonneg hξ.1
  have hS_up : ∀ ξ ∈ Set.Icc (-X) X, S_X ξ ≤ upperS P ξ := by
    intro ξ hξ
    let g : ℝ → ℝ := fun η ↦ Real.exp ((truncRate₁ P / c) * η) * (upperS P η - S_X η)
    have hg_deriv : ∀ η : ℝ,
        HasDerivAt g
          (Real.exp ((truncRate₁ P / c) * η) / c *
            (truncRate₁ P * upperS P η - truncH₁ P θ φ ψ η)) η := by
      intro η
      have hup_d : HasDerivAt (upperS P) 0 η := by
        rw [upperS_def]; exact hasDerivAt_const η P.s0
      convert hasDerivAt_exp_mul_diff (truncRate₁ P) c hup_d (hS_deriv η) using 1
      field_simp [hc_pos.ne']
      ring
    have hg_mono : Monotone g :=
      monotone_of_deriv_nonneg (fun η ↦ (hg_deriv η).differentiableAt) fun η ↦ by
        rw [(hg_deriv η).deriv]
        have hIneq := cfg.upperS_ineq η
        have hH_le := truncH₁_le_of_le P θ (fun z ↦ (hφ_bd z).2) P.s0_pos.le
          (hψ_nonneg η) (lowerI_nonneg _ cfg.ε₂ cfg.M₂ η) (hψ_bd η).1
        have hrew := truncH₁_sub_truncRate₁_mul P θ (upperS P)
          (lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂) η
        have hd0 : deriv (upperS P) η = 0 := by rw [upperS_def]; exact deriv_const η P.s0
        rw [hd0, mul_zero] at hIneq
        exact mul_nonneg (div_nonneg (Real.exp_pos _).le hc_pos.le) (by linarith)
    have h0 : 0 ≤ g (-X) := by
      refine mul_nonneg (Real.exp_pos _).le ?_
      have hneg : S_X (-X) = lowerS P cfg.ε₁ cfg.M₁ (-X) := truncOpFun₁_neg P θ c cfg X φ ψ
      linarith [cfg.lowerS_le_upperS (-X)]
    have hle_g := h0.trans (hg_mono hξ.1)
    linarith [nonneg_of_mul_nonneg_right hle_g (Real.exp_pos _)]
  have hI_low : ∀ ξ ∈ Set.Icc (-X) X,
      lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ ξ ≤ I_X ξ := by
    intro ξ hξ
    by_cases hle : ξ ≤ cornerILow cfg.ε₂ cfg.M₂
    · let g : ℝ → ℝ := fun η ↦
        Real.exp ((truncRate₂ P / c) * η) *
          (I_X η - lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ η)
      have hg_cont : ContinuousOn g (Set.Icc (-X) (cornerILow cfg.ε₂ cfg.M₂)) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hI_cont.sub (continuous_lowerI _ cfg.ε₂ cfg.M₂))).continuousOn
      have hg_deriv : ∀ η ∈ interior (Set.Icc (-X) (cornerILow cfg.ε₂ cfg.M₂)),
          HasDerivAt g
            (Real.exp ((truncRate₂ P / c) * η) / c *
              (truncH₂ P θ φ ψ η -
                c * deriv (lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂) η -
                truncRate₂ P * lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ η)) η := by
        intro η hη
        rw [interior_Icc] at hη
        have hI'_eq := hasDerivAt_lowerI_of_lt (lam₁ := subRootLambda₁ P θ c)
          cfg.hε₂_pos (zero_lt_one.trans cfg.hM₂_gt_one) hη.2
        convert hasDerivAt_exp_mul_diff (truncRate₂ P) c (hI_deriv η) hI'_eq using 1
        rw [hI'_eq.deriv]
        field_simp [hc_pos.ne']
        ring
      have hg_mono : MonotoneOn g (Set.Icc (-X) (cornerILow cfg.ε₂ cfg.M₂)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hg_cont
          (fun η hη ↦ (hg_deriv η hη).differentiableAt.differentiableWithinAt) fun η hη ↦ ?_
        rw [(hg_deriv η hη).deriv]
        rw [interior_Icc] at hη
        have hIneq := (cfg.lowerI_ineq η hη.2.ne).2
        have hH_ge := truncH₂_le_of_le P θ (lowerS_nonneg P cfg.ε₁ cfg.M₁ η) (hφ_bd η).1
          (lowerI_nonneg _ cfg.ε₂ cfg.M₂ η) (fun z ↦ (hψ_bd z).1)
        have hrew := truncH₂_sub_truncRate₂_mul P θ (lowerS P cfg.ε₁ cfg.M₁)
          (lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂) η
        exact mul_nonneg (div_nonneg (Real.exp_pos _).le hc_pos.le) (by linarith)
      have h0 : g (-X) = 0 := by simp [g, I_X, truncOpFun₂_neg]
      have hle_g := hg_mono ⟨le_rfl, h𝔅₂_gt.le⟩ ⟨hξ.1, hle⟩ hξ.1
      rw [h0] at hle_g
      linarith [nonneg_of_mul_nonneg_right hle_g (Real.exp_pos _)]
    · rw [lowerI_of_gt_cornerILow cfg.hε₂_pos (zero_lt_one.trans cfg.hM₂_gt_one)
        (lt_of_not_ge hle)]
      exact varConst_nonneg_of_nonneg (truncRate₂ P) c
        (lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ (-X)) X hc_pos
        (lowerI_nonneg _ cfg.ε₂ cfg.M₂ (-X)) hH₂_nonneg hξ.1
  have hI_up_exp : ∀ ξ ∈ Set.Icc (-X) X,
      I_X ξ ≤ Real.exp (subRootLambda₁ P θ c * ξ) := by
    intro ξ hξ
    let lam₁ := subRootLambda₁ P θ c
    let g : ℝ → ℝ := fun η ↦ Real.exp ((truncRate₂ P / c) * η) * (Real.exp (lam₁ * η) - I_X η)
    have hg_deriv : ∀ η : ℝ,
        HasDerivAt g
          (Real.exp ((truncRate₂ P / c) * η) / c *
            (c * (lam₁ * Real.exp (lam₁ * η)) + truncRate₂ P * Real.exp (lam₁ * η) -
              truncH₂ P θ φ ψ η)) η := fun η ↦ by
      have hexp_d : HasDerivAt (fun x : ℝ ↦ Real.exp (lam₁ * x))
          (lam₁ * Real.exp (lam₁ * η)) η := by
        simpa only [add_zero] using hasDerivAt_exp_const_mul_add lam₁ 0 η
      convert hasDerivAt_exp_mul_diff (truncRate₂ P) c hexp_d (hI_deriv η) using 1
      field_simp [hc_pos.ne']
      ring
    have hg_mono : Monotone g :=
      monotone_of_deriv_nonneg (fun η ↦ (hg_deriv η).differentiableAt) fun η ↦ by
        rw [(hg_deriv η).deriv]
        have hH_exp :
            truncH₂ P θ φ ψ η ≤
              P.d₂ * (Real.exp (lam₁ * (η + Real.sin θ)) + Real.exp (lam₁ * (η - Real.sin θ)) +
                  Real.exp (lam₁ * (η + Real.cos θ)) + Real.exp (lam₁ * (η - Real.cos θ))) +
                P.β * P.s0 * Real.exp (lam₁ * η) := by
          rw [truncH₂_apply]
          have hsum_le :
              ψ (η + Real.sin θ) + ψ (η - Real.sin θ) + ψ (η + Real.cos θ) +
                  ψ (η - Real.cos θ) ≤
                Real.exp (lam₁ * (η + Real.sin θ)) + Real.exp (lam₁ * (η - Real.sin θ)) +
                  Real.exp (lam₁ * (η + Real.cos θ)) + Real.exp (lam₁ * (η - Real.cos θ)) := by
            linarith [(hψ_bd (η + Real.sin θ)).2.trans (upperI_le_exp lam₁ cfg.I₀ _),
              (hψ_bd (η - Real.sin θ)).2.trans (upperI_le_exp lam₁ cfg.I₀ _),
              (hψ_bd (η + Real.cos θ)).2.trans (upperI_le_exp lam₁ cfg.I₀ _),
              (hψ_bd (η - Real.cos θ)).2.trans (upperI_le_exp lam₁ cfg.I₀ _)]
          have hd_le :
              P.d₂ * (ψ (η + Real.sin θ) + ψ (η - Real.sin θ) + ψ (η + Real.cos θ) +
                  ψ (η - Real.cos θ)) ≤
                P.d₂ * (Real.exp (lam₁ * (η + Real.sin θ)) + Real.exp (lam₁ * (η - Real.sin θ)) +
                  Real.exp (lam₁ * (η + Real.cos θ)) + Real.exp (lam₁ * (η - Real.cos θ))) :=
            mul_le_mul_of_nonneg_left hsum_le P.hd₂.le
          have hS_le : φ η ≤ P.s0 := by
            simpa only [upperS_apply] using (hφ_bd η).2
          have hinc_le : sirIncidence P (φ η) (ψ η) ≤ P.β * P.s0 * Real.exp (lam₁ * η) :=
            (sirIncidence_le_mul P (hφ_nonneg η) (hψ_nonneg η)).trans
              (mul_le_mul (mul_le_mul_of_nonneg_left hS_le P.hβ.le)
                ((hψ_bd η).2.trans (upperI_le_exp lam₁ cfg.I₀ η))
                (hψ_nonneg η) (mul_nonneg P.hβ.le P.s0_pos.le))
          linarith
        have hres := linearizedWaveResidual_exp P θ c lam₁ η
        have hexp_d : deriv (fun x : ℝ ↦ Real.exp (lam₁ * x)) η =
            lam₁ * Real.exp (lam₁ * η) := by
          simpa only [add_zero] using (hasDerivAt_exp_const_mul_add lam₁ 0 η).deriv
        rw [hexp_d, charFunc_subRootLambda₁ hR hc, zero_mul, waveShiftOp_apply] at hres
        have hlin_eq :
            c * (lam₁ * Real.exp (lam₁ * η)) + truncRate₂ P * Real.exp (lam₁ * η) =
              P.d₂ * (Real.exp (lam₁ * (η + Real.sin θ)) + Real.exp (lam₁ * (η - Real.sin θ)) +
                Real.exp (lam₁ * (η + Real.cos θ)) + Real.exp (lam₁ * (η - Real.cos θ))) +
                P.β * P.s0 * Real.exp (lam₁ * η) := by
          rw [truncRate₂_def]
          linear_combination -hres
        exact mul_nonneg (div_nonneg (Real.exp_pos _).le hc_pos.le) (by linarith)
    have h0 : 0 ≤ g (-X) := by
      refine mul_nonneg (Real.exp_pos _).le ?_
      have hneg : I_X (-X) = lowerI lam₁ cfg.ε₂ cfg.M₂ (-X) := truncOpFun₂_neg P θ c cfg X φ ψ
      linarith [(cfg.lowerI_le_upperI (-X)).trans (upperI_le_exp lam₁ cfg.I₀ (-X))]
    have hle_g := h0.trans (hg_mono hξ.1)
    linarith [nonneg_of_mul_nonneg_right hle_g (Real.exp_pos _)]
  have hI_up_const : ∀ ξ ∈ Set.Icc (-X) X, I_X ξ ≤ cfg.I₀ := by
    intro ξ hξ
    let g : ℝ → ℝ := fun η ↦ Real.exp ((truncRate₂ P / c) * η) * (cfg.I₀ - I_X η)
    have hg_deriv : ∀ η : ℝ,
        HasDerivAt g
          (Real.exp ((truncRate₂ P / c) * η) / c *
            (truncRate₂ P * cfg.I₀ - truncH₂ P θ φ ψ η)) η := fun η ↦ by
      convert hasDerivAt_exp_mul_diff (truncRate₂ P) c
        (hasDerivAt_const η cfg.I₀) (hI_deriv η) using 1
      field_simp [hc_pos.ne']
      ring
    have hg_mono : Monotone g :=
      monotone_of_deriv_nonneg (fun η ↦ (hg_deriv η).differentiableAt) fun η ↦ by
        rw [(hg_deriv η).deriv]
        have hH_const : truncH₂ P θ φ ψ η ≤ 4 * P.d₂ * cfg.I₀ + sirIncidence P P.s0 cfg.I₀ := by
          rw [truncH₂_apply]
          have hd_le :
              P.d₂ * (ψ (η + Real.sin θ) + ψ (η - Real.sin θ) + ψ (η + Real.cos θ) +
                  ψ (η - Real.cos θ)) ≤ 4 * P.d₂ * cfg.I₀ := by
            have hs := four_shifts_le_const
              (fun z ↦ (hψ_bd z).2.trans (upperI_le_const _ cfg.I₀ z)) θ η
            nlinarith [P.hd₂]
          have hinc_le : sirIncidence P (φ η) (ψ η) ≤ sirIncidence P P.s0 cfg.I₀ :=
            (sirIncidence_mono_left P (hφ_bd η).2 (hψ_nonneg η)).trans
              (sirIncidence_mono_right P P.s0_pos.le (hψ_nonneg η)
                ((hψ_bd η).2.trans (upperI_le_const _ cfg.I₀ η)))
          linarith
        have hinc_I₀ : sirIncidence P P.s0 cfg.I₀ ≤ P.μ₂ * cfg.I₀ := by
          rw [sirIncidence_apply, div_le_iff₀ (P.one_add_α_mul_pos cfg.hI₀_pos.le)]
          have hmul : P.β * P.s0 - P.μ₂ ≤ cfg.I₀ * (P.α * P.μ₂) :=
            (div_le_iff₀ (mul_pos P.hα P.hμ₂)).mp cfg.hI₀
          nlinarith [cfg.hI₀_pos]
        have hrate : truncRate₂ P * cfg.I₀ = 4 * P.d₂ * cfg.I₀ + P.μ₂ * cfg.I₀ := by
          rw [truncRate₂_def]; ring
        exact mul_nonneg (div_nonneg (Real.exp_pos _).le hc_pos.le) (by linarith)
    have h0 : 0 ≤ g (-X) := by
      refine mul_nonneg (Real.exp_pos _).le ?_
      have hneg : I_X (-X) = lowerI (subRootLambda₁ P θ c) cfg.ε₂ cfg.M₂ (-X) :=
        truncOpFun₂_neg P θ c cfg X φ ψ
      linarith [(cfg.lowerI_le_upperI (-X)).trans (upperI_le_const _ cfg.I₀ (-X))]
    have hle_g := h0.trans (hg_mono hξ.1)
    linarith [nonneg_of_mul_nonneg_right hle_g (Real.exp_pos _)]
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [truncOp_apply_fst_of_mem hR hc hX hu x, truncOp_apply_snd_of_mem hR hc hX hu x]
    exact ⟨hS_low x.1 x.2, hS_up x.1 x.2, hI_low x.1 x.2,
      le_min (hI_up_exp x.1 x.2) (hI_up_const x.1 x.2)⟩
  · rw [truncOp_apply_fst_of_mem hR hc hX hu x, truncOp_apply_snd_of_mem hR hc hX hu x, hx]
    exact ⟨truncOpFun₁_neg P θ c cfg X φ ψ, truncOpFun₂_neg P θ c cfg X φ ψ⟩

end Papers.arxiv_2602_16172
