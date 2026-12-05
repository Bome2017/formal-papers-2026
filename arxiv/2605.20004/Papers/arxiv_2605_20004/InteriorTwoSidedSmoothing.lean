module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Algebra
public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Elliptic
public import Papers.arxiv_2605_20004.InteriorLocalizedSymbols
public import Papers.arxiv_2605_20004.InteriorSmoothingAndUniqueness
public import Papers.arxiv_2605_20004.InteriorSymbolCalculus
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical
public import TauCeti.Analysis.Pseudodifferential.Symbol.Topology

import Mathlib.Analysis.Normed.Operator.Extend
import Papers.arxiv_2605_20004.DisjointSupportSmoothing
import Papers.arxiv_2605_20004.DivSchrodSymbolicAction
import Papers.arxiv_2605_20004.UniformBorelParametrix
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Pseudodifferential.Quantization
import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.Pseudodifferential.Symbol.FormalComposition
import TauCeti.Analysis.Pseudodifferential.Symbol.Homogeneous
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

/-!
# Two-Sided Interior Smoothing Operators and Classical Interior Pseudodifferential Operators

Two-sided smoothing operators `IsSmoothingH0Op` on $H^0(\mathbb{R}^n; \mathbb{C})$ factoring
through $H^{-M} \to H^N$ for all $M, N \in \mathbb{N}$, duality-based weak-expectation
preservation, exact left spatial cutoff multiplication `leftSpatialMulClassical`, two-sided
interior classical pseudodifferential operators `IsInteriorClassicalPsiDO` with Sobolev and
$C^\infty$ regularity and symbol compatibility with `interiorSymbolCoeff`, and quantitative
$H^{-M} \to H^N$ factorization bounds for negative-order and disjoint-support symbols in Lean with
standard axioms for Cătălin I. Cârstea, *"A note on several inverse problems with generally random
coefficients"* (`arXiv:2605.20004`).

## Main definitions

* `IsSmoothingH0Op`: two-sided smoothing operators $R : H^0 \to H^0$ factoring continuously
  through $H^{-M} \to H^N$ for all $M, N \in \mathbb{N}$.
* `leftSpatialMulClassical`: exact left multiplication of a classical symbol by a real test
  cutoff $\chi \in \mathcal{D}(\Omega, \mathbb{R})$.
* `IsInteriorClassicalPsiDO`: two-sided interior classical pseudodifferential operators of
  nonpositive order $m \le 0$ on $\Omega$.

## Main results

* `IsSmoothingH0Op.to_isRightSmoothingH0Op`, `.zero`, `.add`, `.neg`, `.sub`, `.smul`,
  `.comp_smulLeftCLM_left`, `.comp_smulLeftCLM_right`, `.exists_factor_real`,
  `isSmoothingH0Op_quantizeSobolev_of_isSmoothing`.
* `norm_inner_inclusion_le_norm_inclusion`, `exists_factor_HN_of_inner_bound`,
  `isSmoothingH0Op_of_uniform_weak_expectation_schwartz`.
* `smulLeftCLM_comp_quantizeSobolev_eq_leftSpatialMulClassical`,
  `IsInteriorClassicalPsiDO.exists_sobolev_factor`,
  `IsInteriorClassicalPsiDO.exists_contDiff_apply_schwartz`,
  `term_eq_of_isInteriorClassicalPsiDO`.
* `factor_HN_of_symbol_le_neg_nat`, `exists_isSmoothingH0Op_disjoint_support_HN`.

## References

* Cătălin I. Cârstea, *"A note on several inverse problems with generally random coefficients"*,
  `arXiv:2605.20004`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function MeasureTheory Metric Set TopologicalSpace
open Topology TauCeti TauCeti.PDE
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform
open scoped InnerProductSpace LineDeriv NNReal Real RealInnerProductSpace SchwartzMap

/-! ### 1. Two-Sided Smoothing Operators `IsSmoothingH0Op` -/

section TwoSidedSmoothing

/-- An operator `R : H⁰(ℝⁿ; ℂ) →L[ℂ] H⁰(ℝⁿ; ℂ)` is *two-sided smoothing* if for all `M, N : ℕ`,
it factors as `R = I_{0, N} ∘ R_MN ∘ I_{-M, 0}` for a bounded operator
`R_MN : H^{-M}(ℝⁿ; ℂ) →L[ℂ] H^N(ℝⁿ; ℂ)`. -/
def IsSmoothingH0Op {n : ℕ}
    (R : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)) : Prop :=
  ∀ M N : ℕ, ∃ R_MN : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{(N : ℝ)}(CoordinateSpace n, ℂ),
    R = BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L R_MN ∘L
      BesselPotentialSpace.inclusion (by linarith : (-(M : ℝ)) ≤ 0)

/-- Characterization of `IsSmoothingH0Op` by continuous factorizations `H^{-M} → H^N`. -/
theorem isSmoothingH0Op_iff {n : ℕ}
    (R : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)) :
    IsSmoothingH0Op R ↔
      ∀ M N : ℕ,
        ∃ R_MN : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{(N : ℝ)}(CoordinateSpace n, ℂ),
          R = BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L R_MN ∘L
            BesselPotentialSpace.inclusion (by linarith : (-(M : ℝ)) ≤ 0) :=
  Iff.rfl

/-- Every two-sided smoothing operator on `H⁰` is right-smoothing. -/
theorem IsSmoothingH0Op.to_isRightSmoothingH0Op {n : ℕ}
    {R : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (hR : IsSmoothingH0Op R) : IsRightSmoothingH0Op R :=
  (isRightSmoothingH0Op_iff R).2 fun M ↦
    let ⟨R_M0, hR_M0⟩ := hR M 0
    ⟨BesselPotentialSpace.inclusion (Nat.cast_nonneg 0) ∘L R_M0, by
      rw [hR_M0, ContinuousLinearMap.comp_assoc]⟩

/-- The zero operator on `H⁰` is two-sided smoothing. -/
@[simp]
theorem IsSmoothingH0Op.zero {n : ℕ} :
    IsSmoothingH0Op (0 : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)) :=
  fun _ _ ↦ ⟨0, by simp⟩

/-- Sum of two-sided smoothing operators on `H⁰`. -/
theorem IsSmoothingH0Op.add {n : ℕ}
    {R₁ R₂ : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (h₁ : IsSmoothingH0Op R₁) (h₂ : IsSmoothingH0Op R₂) :
    IsSmoothingH0Op (R₁ + R₂) := fun M N ↦
  let ⟨A₁, hA₁⟩ := h₁ M N
  let ⟨A₂, hA₂⟩ := h₂ M N
  ⟨A₁ + A₂, by rw [hA₁, hA₂, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]⟩

/-- Negation of a two-sided smoothing operator on `H⁰`. -/
theorem IsSmoothingH0Op.neg {n : ℕ}
    {R : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (hR : IsSmoothingH0Op R) : IsSmoothingH0Op (-R) := fun M N ↦
  let ⟨A, hA⟩ := hR M N
  ⟨-A, by rw [hA, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]⟩

/-- Difference of two-sided smoothing operators on `H⁰`. -/
theorem IsSmoothingH0Op.sub {n : ℕ}
    {R₁ R₂ : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (h₁ : IsSmoothingH0Op R₁) (h₂ : IsSmoothingH0Op R₂) :
    IsSmoothingH0Op (R₁ - R₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Complex scalar multiple of a two-sided smoothing operator on `H⁰`. -/
theorem IsSmoothingH0Op.smul {n : ℕ} (c : ℂ)
    {R : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (hR : IsSmoothingH0Op R) : IsSmoothingH0Op (c • R) := fun M N ↦
  let ⟨A, hA⟩ := hR M N
  ⟨c • A, by rw [hA, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]⟩

private lemma smulLeftCLM_comp_inclusion' {n : ℕ} {r s : ℝ} (h : r ≤ s)
    (φ : 𝓢(CoordinateSpace n, ℂ)) :
    BesselPotentialSpace.smulLeftCLM (F := ℂ) r φ ∘L BesselPotentialSpace.inclusion h =
      BesselPotentialSpace.inclusion h ∘L BesselPotentialSpace.smulLeftCLM (F := ℂ) s φ := by
  ext1 u
  apply BesselPotentialSpace.ext
  simp [BesselPotentialSpace.toDistr_smulLeftCLM, BesselPotentialSpace.toDistr_inclusion]

/-- Left multiplication by a Schwartz function preserves `IsSmoothingH0Op`. -/
theorem IsSmoothingH0Op.comp_smulLeftCLM_left {n : ℕ}
    {R : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (hR : IsSmoothingH0Op R) (φ : 𝓢(CoordinateSpace n, ℂ)) :
    IsSmoothingH0Op (BesselPotentialSpace.smulLeftCLM 0 φ ∘L R) := fun M N ↦ by
  obtain ⟨R_MN, hR_MN⟩ := hR M N
  refine ⟨BesselPotentialSpace.smulLeftCLM (N : ℝ) φ ∘L R_MN, ?_⟩
  rw [hR_MN, ← ContinuousLinearMap.comp_assoc,
    smulLeftCLM_comp_inclusion' (Nat.cast_nonneg N) φ,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]

/-- Right multiplication by a Schwartz function preserves `IsSmoothingH0Op`. -/
theorem IsSmoothingH0Op.comp_smulLeftCLM_right {n : ℕ}
    {R : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (hR : IsSmoothingH0Op R) (φ : 𝓢(CoordinateSpace n, ℂ)) :
    IsSmoothingH0Op (R ∘L BesselPotentialSpace.smulLeftCLM 0 φ) := fun M N ↦ by
  obtain ⟨R_MN, hR_MN⟩ := hR M N
  refine ⟨R_MN ∘L BesselPotentialSpace.smulLeftCLM (-(M : ℝ)) φ, ?_⟩
  rw [hR_MN, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    ← smulLeftCLM_comp_inclusion' (by linarith : -(M : ℝ) ≤ 0) φ,
    ← ContinuousLinearMap.comp_assoc R_MN]

/-- A two-sided smoothing operator on `H⁰` extends to a bounded operator `H^s → H^t` for all real
orders `s, t : ℝ`, agreeing distributionally with `R` on Schwartz functions. -/
theorem IsSmoothingH0Op.exists_factor_real {n : ℕ}
    {R : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ)}
    (hR : IsSmoothingH0Op R) (s t : ℝ) :
    ∃ R_st : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{t}(CoordinateSpace n, ℂ),
      ∀ u : 𝓢(CoordinateSpace n, ℂ),
        (R_st (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toDistr =
          (R (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)).toDistr := by
  let M : ℕ := ⌈max (-s) 0⌉₊
  let N : ℕ := ⌈max t 0⌉₊
  have hMs : -(M : ℝ) ≤ s := by
    have h1 : -s ≤ (M : ℝ) := (le_max_left (-s) 0).trans (Nat.le_ceil _)
    linarith
  have htN : t ≤ (N : ℝ) := (le_max_left t 0).trans (Nat.le_ceil _)
  obtain ⟨R_MN, hR_MN⟩ := hR M N
  refine ⟨BesselPotentialSpace.inclusion htN ∘L R_MN ∘L BesselPotentialSpace.inclusion hMs,
    fun u ↦ ?_⟩
  rw [hR_MN]
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]

/-- The `H⁰` quantization of a compactly spatially supported smoothing symbol of nonpositive order
`m ≤ 0` is two-sided smoothing on `H⁰`. -/
theorem isSmoothingH0Op_quantizeSobolev_of_isSmoothing {n : ℕ} {m : ℝ} (hm : m ≤ 0)
    (r : Symbol n ℂ ℂ m) (hr_sm : r.IsSmoothing) (hr_supp : r.HasCompactSpatialSupport) :
    IsSmoothingH0Op
      (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
        r.quantizeSobolev hr_supp 0) := fun M N ↦ by
  obtain ⟨r', hr'⟩ := Symbol.isSmoothing_iff.1 hr_sm (-(M : ℝ) - (N : ℝ))
  have hr'_supp : r'.HasCompactSpatialSupport := hr_supp.of_coefficient_eq hr'
  refine ⟨BesselPotentialSpace.inclusion (by linarith : (N : ℝ) ≤ -(M : ℝ) - (-(M : ℝ) - (N : ℝ)))
      ∘L r'.quantizeSobolev hr'_supp (-(M : ℝ)),
    BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
      BesselPotentialSpace.ext ?_⟩
  ext φ
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM,
    Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply, hr']

/-- Duality pairing bound between `H⁰` and `H^N` via the inclusion `H⁰ ↪ H^{-N}`. -/
theorem norm_inner_inclusion_le_norm_inclusion {n : ℕ} (N : ℕ)
    (z₀ : H^{0}(CoordinateSpace n, ℂ)) (w : H^{(N : ℝ)}(CoordinateSpace n, ℂ)) :
    ‖inner ℂ z₀ (BesselPotentialSpace.inclusion (Nat.cast_nonneg N) w)‖ ≤
      ‖BesselPotentialSpace.inclusion (by linarith : -(N : ℝ) ≤ 0) z₀‖ * ‖w‖ := by
  refine (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ)
    (p := 2) 0 ENNReal.ofNat_ne_top).induction ?_ ?_ z₀
  · rintro _ ⟨φ, rfl⟩
    rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
    refine (BesselPotentialSpace.norm_inner_inclusion_le (m := 0) (s := (N : ℝ))
      (Nat.cast_nonneg N) φ w).trans ?_
    gcongr
    exact BesselPotentialSpace.norm_le_of_toDistr_eq (by linarith) (by simp)
  · exact isClosed_le (continuous_id.inner continuous_const).norm
      ((BesselPotentialSpace.inclusion (by linarith : -(N : ℝ) ≤ 0)).continuous.norm.mul
        continuous_const)

/-- Quantitative `H^{-M} → H^N` factorization of an `H⁰` operator from a bilinear Schwartz pairing
bound against `H^{-M}` and `H^{-N}` norms. -/
theorem exists_factor_HN_of_inner_bound {n : ℕ} (M N : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (R : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (hbound : ∀ φ ψ : 𝓢(CoordinateSpace n, ℂ),
      ‖inner ℂ (R (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 φ‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM (-(N : ℝ)) 2 ψ‖) :
    ∃ R_MN : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{(N : ℝ)}(CoordinateSpace n, ℂ),
      R = BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L R_MN ∘L
        BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) ∧
      ‖R_MN‖ ≤ C := by
  let ι₀ := SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ) 0 2
  let ιM := SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ) (-(M : ℝ)) 2
  have hEx : ∀ φ : 𝓢(CoordinateSpace n, ℂ),
      ∃ y : H^{(N : ℝ)}(CoordinateSpace n, ℂ),
        BesselPotentialSpace.inclusion (Nat.cast_nonneg N) y = R (ι₀ φ) ∧
          ‖y‖ ≤ C * ‖ιM φ‖ := fun φ ↦ by
    refine BesselPotentialSpace.exists_inclusion_eq_and_norm_le (m := 0) (r := (N : ℝ))
      (Nat.cast_nonneg N) (mul_nonneg hC (norm_nonneg _)) (R (ι₀ φ)) fun ψ ↦ ?_
    rw [norm_inner_symm]
    refine (hbound φ ψ).trans ?_
    gcongr
    exact BesselPotentialSpace.norm_le_of_toDistr_eq (by linarith) (by simp)
  choose Y hY_eq hY_norm using hEx
  have hinj := BesselPotentialSpace.inclusion_injective (E := CoordinateSpace n) (G := ℂ) (p := 2)
    (Nat.cast_nonneg N)
  let Y_lin : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] H^{(N : ℝ)}(CoordinateSpace n, ℂ) :=
    { toFun := Y
      map_add' := fun φ₁ φ₂ ↦ hinj (by simp [hY_eq])
      map_smul' := fun c φ ↦ hinj (by simp [hY_eq]) }
  have hdense : DenseRange ιM.toLinearMap :=
    SchwartzMap.denseRange_toBesselPotentialSpaceCLM (-(M : ℝ)) ENNReal.ofNat_ne_top
  refine ⟨Y_lin.extendOfNorm ιM.toLinearMap, ?_,
    LinearMap.opNorm_extendOfNorm_le hdense hC hY_norm⟩
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun φ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
  have hExt : Y_lin.extendOfNorm ιM.toLinearMap (ιM φ) = Y φ :=
    LinearMap.extendOfNorm_eq hdense ⟨C, hY_norm⟩ φ
  rw [hExt, hY_eq]

/-- **Uniform weak expectations preserve two-sided smoothing** (Schwartz-test form): if `RBar` is
represented weakly on Schwartz functions as the `μ`-integral of a family `R x` whose `H^{-M} → H^N`
factors have `μ`-a.e. uniformly bounded norms for all `M, N : ℕ`, then `RBar` satisfies
`IsSmoothingH0Op`. -/
theorem isSmoothingH0Op_of_uniform_weak_expectation_schwartz {n : ℕ}
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsFiniteMeasure μ]
    (R : 𝒳 → H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (RBar : H^{0}(CoordinateSpace n, ℂ) →L[ℂ] H^{0}(CoordinateSpace n, ℂ))
    (hExp : ∀ φ ψ : 𝓢(CoordinateSpace n, ℂ),
      Integrable (fun x ↦ inner ℂ (R x (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ)) μ ∧
      inner ℂ (RBar (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ) =
        ∫ x, inner ℂ (R x (SchwartzMap.toBesselPotentialSpaceCLM 0 2 φ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 ψ) ∂μ)
    (hUnif : ∀ M N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ,
      ∃ R_MN : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{(N : ℝ)}(CoordinateSpace n, ℂ),
        R x = BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L R_MN ∘L
          BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) ∧ ‖R_MN‖ ≤ C) :
    IsSmoothingH0Op RBar := fun M N ↦ by
  obtain ⟨C, hC0, hC⟩ := hUnif M N
  let K : ℝ := μ.real Set.univ * C
  have hK0 : 0 ≤ K := mul_nonneg ENNReal.toReal_nonneg hC0
  let ι₀ := SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ) 0 2
  let ιM := SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ) (-(M : ℝ)) 2
  let ιN := SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ) (-(N : ℝ)) 2
  have hbound : ∀ φ ψ : 𝓢(CoordinateSpace n, ℂ),
      ‖inner ℂ (RBar (ι₀ φ)) (ι₀ ψ)‖ ≤ K * ‖ιM φ‖ * ‖ιN ψ‖ := fun φ ψ ↦ by
    obtain ⟨hInt, hEq⟩ := hExp φ ψ
    rw [hEq]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hInt.norm
      (integrable_const (C * ‖ιM φ‖ * ‖ιN ψ‖)) ?_).trans_eq
      (by rw [integral_const, smul_eq_mul]; dsimp [K]; ring))
    filter_upwards [hC] with x ⟨R_MN, hR_MN, hR_MN_norm⟩
    rw [hR_MN, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM, norm_inner_symm]
    refine (norm_inner_inclusion_le_norm_inclusion N (ι₀ ψ) (R_MN (ιM φ))).trans ?_
    rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
    calc ‖ιN ψ‖ * ‖R_MN (ιM φ)‖
        ≤ ‖ιN ψ‖ * (C * ‖ιM φ‖) := by
          gcongr
          exact (R_MN.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR_MN_norm (norm_nonneg _))
      _ = C * ‖ιM φ‖ * ‖ιN ψ‖ := by ring
  obtain ⟨R_MN, hEq, -⟩ := exists_factor_HN_of_inner_bound M N hK0 RBar hbound
  exact ⟨R_MN, hEq⟩

end TwoSidedSmoothing

/-! ### 2. Exact Left Spatial Cutoff Multiplication and `IsInteriorClassicalPsiDO` -/

section InteriorClassicalPsiDO

/-- Exact left multiplication of a classical symbol `b` by a real test cutoff `χ ∈ 𝓓(Ω, ℝ)`. -/
def leftSpatialMulClassical {n : ℕ} {Ω : Opens (CoordinateSpace n)} {m : ℝ}
    (χ : 𝓓(Ω, ℝ)) (b : ClassicalSymbol n ℂ ℂ m) : ClassicalSymbol n ℂ ℂ m :=
  ClassicalSymbol.inclusion 0 (by ring)
    ((ClassicalSymbol.ofSpatialSchwartz ℂ (testToSchwartzC χ)).comp b)

/-- Pointwise symbol coefficient formula for `leftSpatialMulClassical χ b`. -/
theorem coefficient_toSymbol_leftSpatialMulClassical {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {m : ℝ} (χ : 𝓓(Ω, ℝ)) (b : ClassicalSymbol n ℂ ℂ m) (x ξ : CoordinateSpace n) :
    (leftSpatialMulClassical χ b).toSymbol.coefficient (x, ξ) =
      ((χ x : ℝ) : ℂ) • b.toSymbol.coefficient (x, ξ) := by
  unfold leftSpatialMulClassical
  rw [ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion,
    ClassicalSymbol.toSymbol_comp, Symbol.coefficient_comp,
    ClassicalSymbol.toSymbol_ofSpatialSchwartz, Symbol.coefficient_ofSpatialSchwartz,
    testToSchwartzC_apply, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]

/-- `leftSpatialMulClassical χ b` vanishes spatially outside `tsupport χ`. -/
theorem coefficient_toSymbol_leftSpatialMulClassical_eq_zero_of_notMem {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} {m : ℝ} (χ : 𝓓(Ω, ℝ)) (b : ClassicalSymbol n ℂ ℂ m)
    {x : CoordinateSpace n} (hx : x ∉ tsupport (χ : CoordinateSpace n → ℝ))
    (ξ : CoordinateSpace n) :
    (leftSpatialMulClassical χ b).toSymbol.coefficient (x, ξ) = 0 := by
  rw [coefficient_toSymbol_leftSpatialMulClassical, image_eq_zero_of_notMem_tsupport hx,
    Complex.ofReal_zero, zero_smul]

/-- `leftSpatialMulClassical χ b` always has compact spatial support (inside `tsupport χ`). -/
theorem hasCompactSpatialSupport_leftSpatialMulClassical {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {m : ℝ} (χ : 𝓓(Ω, ℝ)) (b : ClassicalSymbol n ℂ ℂ m) :
    (leftSpatialMulClassical χ b).toSymbol.HasCompactSpatialSupport :=
  Symbol.hasCompactSpatialSupport_iff.2 ⟨tsupport (χ : CoordinateSpace n → ℝ),
    χ.hasCompactSupport.isCompact,
    fun _ hx ξ ↦ coefficient_toSymbol_leftSpatialMulClassical_eq_zero_of_notMem χ b hx ξ⟩

/-- Every homogeneous expansion term of `leftSpatialMulClassical χ b` is multiplied pointwise by
`χ x`. -/
theorem coefficient_term_leftSpatialMulClassical {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {m : ℝ} (χ : 𝓓(Ω, ℝ)) (b : ClassicalSymbol n ℂ ℂ m) (j : ℕ) (x ξ : CoordinateSpace n) :
    ((leftSpatialMulClassical χ b).term j).coefficient (x, ξ) =
      ((χ x : ℝ) : ℂ) • (b.term j).coefficient (x, ξ) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  unfold leftSpatialMulClassical
  rw [ClassicalSymbol.term_inclusion_zero, HomogeneousSymbol.coefficient_castDegree,
    ClassicalSymbol.term_comp, ClassicalSymbol.coefficient_compTerms]
  rw [Finset.sum_eq_single 0]
  · rw [Nat.sub_zero, ← ClassicalSymbol.coefficient_principal,
      ClassicalSymbol.coefficient_principal_ofSpatialSchwartz_of_ne_zero _ _ hξ,
      testToSchwartzC_apply, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
  · intro i _ hi0
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    rw [ClassicalSymbol.term_ofSpatialSchwartz_succ, HomogeneousSymbol.coefficient_zero,
      Pi.zero_apply, ContinuousLinearMap.zero_comp]
  · simp

/-- Left multiplication by `M_χ` on `H⁰` intertwines `Op_0(b)` with
`Op_0(leftSpatialMulClassical χ b)` exactly. -/
theorem smulLeftCLM_comp_quantizeSobolev_eq_leftSpatialMulClassical {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} {m : ℝ} (hm : m ≤ 0)
    (χ : 𝓓(Ω, ℝ)) (b : ClassicalSymbol n ℂ ℂ m) (hb : b.toSymbol.HasCompactSpatialSupport) :
    BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L
        (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          b.toSymbol.quantizeSobolev hb 0) =
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
        (leftSpatialMulClassical χ b).toSymbol.quantizeSobolev
          (hasCompactSpatialSupport_leftSpatialMulClassical χ b) 0 := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_smulLeftCLM,
    BesselPotentialSpace.toDistr_inclusion, TemperedDistribution.smulLeftCLM_apply_apply,
    Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply (testToSchwartzC χ).hasTemperateGrowth,
    testToSchwartzC_apply, quantizeSchwartzValue_def, quantizeSchwartzValue_def]
  have hpull : (∫ ζ : CoordinateSpace n,
      𝐞 ⟪ζ, x⟫ • (leftSpatialMulClassical χ b).toSymbol.coefficient (x, (2 * π) • ζ) (𝓕 u ζ)) =
      ((χ x : ℝ) : ℂ) * ∫ ζ : CoordinateSpace n,
        𝐞 ⟪ζ, x⟫ • b.toSymbol.coefficient (x, (2 * π) • ζ) (𝓕 u ζ) := by
    have hfn : (fun ζ : CoordinateSpace n ↦
        𝐞 ⟪ζ, x⟫ • (leftSpatialMulClassical χ b).toSymbol.coefficient (x, (2 * π) • ζ) (𝓕 u ζ)) =
        fun ζ : CoordinateSpace n ↦ ((χ x : ℝ) : ℂ) •
          (𝐞 ⟪ζ, x⟫ • b.toSymbol.coefficient (x, (2 * π) • ζ) (𝓕 u ζ)) := by
      funext ζ
      rw [coefficient_toSymbol_leftSpatialMulClassical, smul_apply, smul_comm]
    rw [hfn, integral_smul, smul_eq_mul]
  rw [hpull]
  simp only [smul_eq_mul]
  ring

/-- A bounded operator `T : L²(Ω; ℝ) →L[ℝ] L²(Ω; ℝ)` is a *two-sided interior classical
pseudodifferential operator* of order `m ≤ 0` on `Ω` if for every pair of interior cutoffs
`χ, ψ ∈ 𝓓(Ω, ℝ)` with `tsupport χ ⊆ interior {z | ψ z = 1}`, `M_χ ∘ extendComplexOp Ω T ∘ M_ψ`
agrees modulo `IsSmoothingH0Op` with `Op_0(b)` for a classical symbol `b` of order `m` supported
inside a compact subset `K ⊆ Ω`. -/
def IsInteriorClassicalPsiDO {n : ℕ} (Ω : Opens (CoordinateSpace n))
    (T : L2Space Ω →L[ℝ] L2Space Ω) (m : ℝ) (hm : m ≤ 0) : Prop :=
  ∀ χ ψ : 𝓓(Ω, ℝ), tsupport (χ : CoordinateSpace n → ℝ) ⊆ interior {z | ψ z = 1} →
    ∃ (K : Set (CoordinateSpace n)) (b : ClassicalSymbol n ℂ ℂ m)
      (hb : b.toSymbol.HasCompactSpatialSupport),
      IsCompact K ∧ K ⊆ (Ω : Set (CoordinateSpace n)) ∧
      (∀ x ∉ K, ∀ ξ, b.toSymbol.coefficient (x, ξ) = 0) ∧
      IsSmoothingH0Op
        (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L extendComplexOp Ω T ∘L
            BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
            b.toSymbol.quantizeSobolev hb 0)

/-- Characterization of `IsInteriorClassicalPsiDO`. -/
theorem isInteriorClassicalPsiDO_iff {n : ℕ} (Ω : Opens (CoordinateSpace n))
    (T : L2Space Ω →L[ℝ] L2Space Ω) (m : ℝ) (hm : m ≤ 0) :
    IsInteriorClassicalPsiDO Ω T m hm ↔
      ∀ χ ψ : 𝓓(Ω, ℝ), tsupport (χ : CoordinateSpace n → ℝ) ⊆ interior {z | ψ z = 1} →
        ∃ (K : Set (CoordinateSpace n)) (b : ClassicalSymbol n ℂ ℂ m)
          (hb : b.toSymbol.HasCompactSpatialSupport),
          IsCompact K ∧ K ⊆ (Ω : Set (CoordinateSpace n)) ∧
          (∀ x ∉ K, ∀ ξ, b.toSymbol.coefficient (x, ξ) = 0) ∧
          IsSmoothingH0Op
            (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L extendComplexOp Ω T ∘L
                BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
              BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
                b.toSymbol.quantizeSobolev hb 0) :=
  Iff.rfl

/-- Transport `IsInteriorClassicalPsiDO` along an equality of operators. -/
theorem isInteriorClassicalPsiDO_cast {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T₁ T₂ : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0} (hT : T₁ = T₂)
    (h₁ : IsInteriorClassicalPsiDO Ω T₁ m hm) : IsInteriorClassicalPsiDO Ω T₂ m hm :=
  hT ▸ h₁

/-- Every two-sided interior classical pseudodifferential operator of order `m ≤ 0` admits a
bounded Sobolev mapping `H^s → H^{s - m}` for every `s : ℝ` after localization by `χ, ψ`. -/
theorem IsInteriorClassicalPsiDO.exists_sobolev_factor {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0}
    (hT : IsInteriorClassicalPsiDO Ω T m hm)
    {χ ψ : 𝓓(Ω, ℝ)} (hχψ : tsupport (χ : CoordinateSpace n → ℝ) ⊆ interior {z | ψ z = 1})
    (s : ℝ) :
    ∃ A_s : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{s - m}(CoordinateSpace n, ℂ),
      ∀ u : 𝓢(CoordinateSpace n, ℂ),
        (A_s (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toDistr =
          ((BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L extendComplexOp Ω T ∘L
            BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ))
              (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)).toDistr := by
  obtain ⟨_, b, hb, _, _, _, hSm⟩ := hT χ ψ hχψ
  obtain ⟨R_s, hR_s⟩ := hSm.exists_factor_real s (s - m)
  refine ⟨R_s + b.toSymbol.quantizeSobolev hb s, fun u ↦ ?_⟩
  have hqb : (b.toSymbol.quantizeSobolev hb s
      (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)).toDistr =
      (b.toSymbol.quantizeSobolev hb 0
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)).toDistr := by
    ext φ
    simp only [Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
  have hsub : ((BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L extendComplexOp Ω T ∘L
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
        b.toSymbol.quantizeSobolev hb 0)
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)).toDistr =
      ((BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L extendComplexOp Ω T ∘L
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)).toDistr -
      (b.toSymbol.quantizeSobolev hb 0
        (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)).toDistr := by
    rw [sub_apply, BesselPotentialSpace.toDistr_sub]
    simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion]
  rw [add_apply, BesselPotentialSpace.toDistr_add, hR_s u, hsub, hqb, sub_add_cancel]

/-- Applying a localized two-sided interior classical pseudodifferential operator to any Schwartz
function produces an element of `H⁰` whose `L²` representative agrees almost everywhere with a
smooth function `g : C^∞(ℝⁿ, ℂ)`. -/
theorem IsInteriorClassicalPsiDO.exists_contDiff_apply_schwartz {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} {T : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0}
    (hT : IsInteriorClassicalPsiDO Ω T m hm)
    {χ ψ : 𝓓(Ω, ℝ)} (hχψ : tsupport (χ : CoordinateSpace n → ℝ) ⊆ interior {z | ψ z = 1})
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    ∃ g : CoordinateSpace n → ℂ, ContDiff ℝ ∞ g ∧
      ((BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L extendComplexOp Ω T ∘L
        BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ))
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)).toLp =ᵐ[volume] g := by
  set v := (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L extendComplexOp Ω T ∘L
    BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ))
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)
  have hMem : ∀ s : ℝ, TemperedDistribution.MemSobolev s 2 (v.toLp : 𝓢'(CoordinateSpace n, ℂ)) :=
    fun s ↦ by
      obtain ⟨A, hA⟩ := hT.exists_sobolev_factor hχψ (s + m)
      have hdist : (v.toLp : 𝓢'(CoordinateSpace n, ℂ)) =
          (A (SchwartzMap.toBesselPotentialSpaceCLM (s + m) 2 u)).toDistr := by
        rw [BesselPotentialSpace.toTemperedDistribution_toLp_zero, ← hA u]
      have hms : s + m - m = s := by ring
      have hmem := (A (SchwartzMap.toBesselPotentialSpaceCLM (s + m) 2 u)).memSobolev_toDistr
      rw [← hdist] at hmem
      rwa [hms] at hmem
  let s₀ : ℝ := (Module.finrank ℝ (CoordinateSpace n) : ℝ) / 2 + 1
  have hs₀ : Module.finrank ℝ (CoordinateSpace n) < 2 * s₀ := by dsimp [s₀]; linarith
  obtain ⟨g, hg⟩ := (hMem s₀).exists_zeroAtInftyContinuousMap_ae_eq hs₀
  exact ⟨g, TemperedDistribution.contDiff_of_forall_memSobolev_of_ae_eq hMem g.continuous hg, hg⟩

/-- Any classical symbol representing `M_χ ∘ extendComplexOp Ω T ∘ M_ψ` modulo `IsSmoothingH0Op` has
homogeneous expansion terms equal to `χ(x) * interiorSymbolCoeff hRight j x ξ` on `Ω × (ℝⁿ \ {0})`.
-/
theorem term_eq_of_isInteriorClassicalPsiDO {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T : L2Space Ω →L[ℝ] L2Space Ω} {m : ℝ} {hm : m ≤ 0}
    (hRight : HasInteriorRightSymbol Ω T m hm)
    {χ ψ : 𝓓(Ω, ℝ)} (hχψ : tsupport (χ : CoordinateSpace n → ℝ) ⊆ interior {z | ψ z = 1})
    {b : ClassicalSymbol n ℂ ℂ m} (hb : b.toSymbol.HasCompactSpatialSupport)
    (hSm : IsSmoothingH0Op
      (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L extendComplexOp Ω T ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          b.toSymbol.quantizeSobolev hb 0))
    (j : ℕ) {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    (b.term j).coefficient (x, ξ) 1 = ((χ x : ℝ) : ℂ) * interiorSymbolCoeff hRight j x ξ := by
  obtain ⟨_, b_r, hb_r, _, _, _, hSm_r⟩ := (hasInteriorRightSymbol_iff Ω T m hm).1 hRight ψ
  have hSm_r' : IsRightSmoothingH0Op
      (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L extendComplexOp Ω T ∘L
          BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          (leftSpatialMulClassical χ b_r).toSymbol.quantizeSobolev
            (hasCompactSpatialSupport_leftSpatialMulClassical χ b_r) 0) := by
    have h := hSm_r.comp_left (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ))
    rw [ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_assoc,
      smulLeftCLM_comp_quantizeSobolev_eq_leftSpatialMulClassical hm χ b_r hb_r] at h
    exact h
  have hDiff : IsRightSmoothingH0Op
      (BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          b.toSymbol.quantizeSobolev hb 0 -
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          (leftSpatialMulClassical χ b_r).toSymbol.quantizeSobolev
            (hasCompactSpatialSupport_leftSpatialMulClassical χ b_r) 0) := by
    have h := hSm_r'.sub hSm.to_isRightSmoothingH0Op
    have hcancel :
        (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L extendComplexOp Ω T ∘L
            BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
            (leftSpatialMulClassical χ b_r).toSymbol.quantizeSobolev
              (hasCompactSpatialSupport_leftSpatialMulClassical χ b_r) 0) -
        (BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC χ) ∘L extendComplexOp Ω T ∘L
            BesselPotentialSpace.smulLeftCLM 0 (testToSchwartzC ψ) -
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
            b.toSymbol.quantizeSobolev hb 0) =
        BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
            b.toSymbol.quantizeSobolev hb 0 -
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
            (leftSpatialMulClassical χ b_r).toSymbol.quantizeSobolev
              (hasCompactSpatialSupport_leftSpatialMulClassical χ b_r) 0 := by
      abel
    rwa [hcancel] at h
  have hterm := term_eq_of_sub_isRightSmoothingH0Op hm b (leftSpatialMulClassical χ b_r) hb
    (hasCompactSpatialSupport_leftSpatialMulClassical χ b_r) hDiff j
  have hval : (b.term j).coefficient (x, ξ) 1 =
      ((χ x : ℝ) : ℂ) * (b_r.term j).coefficient (x, ξ) 1 := by
    rw [hterm, coefficient_term_leftSpatialMulClassical, smul_apply, smul_eq_mul]
  rw [hval]
  by_cases hxχ : x ∈ tsupport (χ : CoordinateSpace n → ℝ)
  · have hψ_nhds : ∀ᶠ y in 𝓝 x, ψ y = 1 := mem_interior_iff_mem_nhds.1 (hχψ hxχ)
    rw [interiorSymbolCoeff_eq_term hRight j hx hξ hψ_nhds hb_r hSm_r]
  · rw [image_eq_zero_of_notMem_tsupport hxχ, Complex.ofReal_zero, zero_mul, zero_mul]

end InteriorClassicalPsiDO

/-! ### 3. Quantitative Two-Sided Factorization Helpers -/

section QuantitativeFactorization

/-- Any compactly spatially supported symbol `a` of order `d ≤ -M - N` supported inside `K`
factors through `H^{-M} → H^N` with operator norm bounded by a fixed constant multiple of finitely
many spatial seminorms of `a`. -/
theorem factor_HN_of_symbol_le_neg_nat {n : ℕ} {d : ℝ} (M N : ℕ)
    (hd : d ≤ -(M : ℝ) - (N : ℝ)) (K : Compacts (CoordinateSpace n)) :
    ∃ (t : Finset (List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n ℂ ℂ d) (ha : a.HasCompactSpatialSupport),
        (∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) →
        ∃ R_MN : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{(N : ℝ)}(CoordinateSpace n, ℂ),
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - d) ∘L
              a.quantizeSobolev ha 0 =
            BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L R_MN ∘L
              BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) ∧
          ‖R_MN‖ ≤ C * ∑ α ∈ t, Symbol.seminorm K α [] a := by
  obtain ⟨t, C, hC0, hC⟩ :=
    Symbol.exists_norm_quantizeSobolev_le_sum_seminorm (V := ℂ) (W := ℂ) (m := d) K (-(M : ℝ))
  refine ⟨t, C, hC0, fun a ha haK ↦ ?_⟩
  let R_MN : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{(N : ℝ)}(CoordinateSpace n, ℂ) :=
    BesselPotentialSpace.inclusion (by linarith : (N : ℝ) ≤ -(M : ℝ) - d) ∘L
      a.quantizeSobolev ha (-(M : ℝ))
  refine ⟨R_MN, ?_, ?_⟩
  · ext u : 1
    simp only [R_MN, ContinuousLinearMap.comp_apply]
    have hcomp := DFunLike.congr_fun
      (Symbol.inclusion_comp_quantizeSobolev ha (by linarith : -(M : ℝ) ≤ 0)) u
    simp only [ContinuousLinearMap.comp_apply] at hcomp
    rw [← hcomp, BesselPotentialSpace.inclusion_inclusion,
      BesselPotentialSpace.inclusion_inclusion]
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (BesselPotentialSpace.norm_inclusion_le _)
      (norm_nonneg _)).trans ?_
    simpa only [one_mul] using hC a ha haK

private def bessDiffOp {n : ℕ} (w : 𝓢(CoordinateSpace n, ℂ))
    (hw : HasCompactSupport (w : CoordinateSpace n → ℂ)) : 𝓢(CoordinateSpace n, ℂ) :=
  divSchrodApplySchwartz (fun _ ↦ 1) (fun _ ↦ (2 * π) ^ 2) contDiff_const contDiff_const w hw

private lemma hasTemperateGrowth_norm_sq_add_const_complex {n : ℕ} (c : ℝ) :
    Function.HasTemperateGrowth fun ξ : CoordinateSpace n ↦ (((‖ξ‖ ^ 2 + c : ℝ) : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp
    ((Function.hasTemperateGrowth_norm_sq (CoordinateSpace n)).add
      (Function.HasTemperateGrowth.const c))

private lemma bessDiffOp_eq_fourierMultiplierCLM {n : ℕ} (w : 𝓢(CoordinateSpace n, ℂ))
    (hw : HasCompactSupport (w : CoordinateSpace n → ℂ)) :
    bessDiffOp w hw =
      SchwartzMap.fourierMultiplierCLM ℂ
        (fun ζ : CoordinateSpace n ↦ (((2 * π) ^ 2 * (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ)) w := by
  ext x
  rw [bessDiffOp, divSchrodApplySchwartz_apply]
  have hsym : divSchrodDiffSymbol (n := n) (fun _ ↦ 1) (fun _ ↦ (2 * π) ^ 2) =
      fun p ↦ (((‖p.2‖ ^ 2 + (2 * π) ^ 2 : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ ℂ := by
    ext ⟨y, ξ⟩
    rw [divSchrodDiffSymbol_apply]
    have hld : ∀ j : Fin n, lineDeriv ℝ (fun _ : CoordinateSpace n ↦ (1 : ℝ)) y
        (EuclideanSpace.single j (1 : ℝ)) = 0 := fun j ↦ by
      rw [DifferentiableAt.lineDeriv_eq_fderiv (differentiableAt_const _), fderiv_const_apply]
      simp
    simp [hld]
  rw [hsym, TauCeti.quantizeSchwartzValue_eq_fourierMultiplierCLM
    (hasTemperateGrowth_norm_sq_add_const_complex ((2 * π) ^ 2)) w x]
  have hmul : (fun ζ : CoordinateSpace n ↦ (((‖(2 * π) • ζ‖ ^ 2 + (2 * π) ^ 2 : ℝ) : ℂ))) =
      fun ζ : CoordinateSpace n ↦ (((2 * π) ^ 2 * (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ) := by
    funext ζ
    rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le, mul_pow]
    congr 1; ring
  rw [hmul]

private lemma norm_toBesselPotentialSpaceCLM_add_two_eq {n : ℕ} (s : ℝ)
    (w : 𝓢(CoordinateSpace n, ℂ)) (hw : HasCompactSupport (w : CoordinateSpace n → ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 2) 2 w‖ =
      ((2 * π) ^ 2)⁻¹ * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (bessDiffOp w hw)‖ := by
  let g : CoordinateSpace n → ℂ := fun ζ ↦ (((2 * π) ^ 2 * (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ)
  have hg : g.HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      ((Function.HasTemperateGrowth.const ((2 * π) ^ 2)).mul
        ((Function.HasTemperateGrowth.const (1 : ℝ)).add
          (Function.hasTemperateGrowth_norm_sq (CoordinateSpace n))))
  have hFour : ∀ ξ, (𝓕 (bessDiffOp w hw) : 𝓢(CoordinateSpace n, ℂ)) ξ =
      g ξ • (𝓕 w : 𝓢(CoordinateSpace n, ℂ)) ξ := fun ξ ↦ by
    let f : 𝓢(CoordinateSpace n, ℂ) := SchwartzMap.smulLeftCLM ℂ g (𝓕 w)
    have hf_eq : 𝓕 (𝓕⁻ (f : CoordinateSpace n → ℂ)) = (f : CoordinateSpace n → ℂ) :=
      Continuous.fourier_fourierInv_eq f.continuous f.integrable
        (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).integrable)
    have hw' : ((𝓕 (bessDiffOp w hw) : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) =
        (f : CoordinateSpace n → ℂ) := by
      rw [bessDiffOp_eq_fourierMultiplierCLM, SchwartzMap.fourierMultiplierCLM_apply]
      change ((𝓕 (𝓕⁻ f) : 𝓢(CoordinateSpace n, ℂ)) : CoordinateSpace n → ℂ) = _
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, hf_eq]
    simpa [f, SchwartzMap.smulLeftCLM_apply_apply hg] using congrFun hw' ξ
  let lhsFn : CoordinateSpace n → ℂ := fun ξ ↦
    (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • (𝓕 (bessDiffOp w hw) : 𝓢(CoordinateSpace n, ℂ)) ξ
  let rhsFn : CoordinateSpace n → ℂ := fun ξ ↦
    (((1 + ‖ξ‖ ^ 2) ^ ((s + 2) / 2) : ℝ) : ℂ) • (𝓕 w : 𝓢(CoordinateSpace n, ℂ)) ξ
  have hfn : lhsFn = (((2 * π) ^ 2 : ℝ) : ℂ) • rhsFn := by
    funext ξ
    simp only [lhsFn, rhsFn, Pi.smul_apply, hFour, g, smul_smul, ← Complex.ofReal_mul]
    congr 2
    have hpos : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * ((2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2))
        = (2 * π) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2)) := by ring
      _ = (2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (s / 2 + 1) := by rw [← Real.rpow_add_one hpos.ne']
      _ = (2 * π) ^ 2 * (1 + ‖ξ‖ ^ 2) ^ ((s + 2) / 2) := by congr 2; ring
  have h2pi_pos : (0 : ℝ) < (2 * π) ^ 2 := by positivity
  have hnorm_eq : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (bessDiffOp w hw)‖ =
      (2 * π) ^ 2 * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 2) 2 w‖ := by
    rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, SchwartzMap.norm_toBesselPotentialSpaceCLM]
    change (eLpNorm lhsFn 2 volume).toReal = (2 * π) ^ 2 * (eLpNorm rhsFn 2 volume).toReal
    rw [hfn, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg h2pi_pos.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal h2pi_pos.le]
  rw [hnorm_eq, inv_mul_cancel_left₀ h2pi_pos.ne']

private def bessStep {n : ℕ} {r : ℝ} (a : Symbol n ℂ ℂ r) : Symbol n ℂ ℂ (2 + r) :=
  ∑ k ∈ Finset.range 3, Symbol.inclusion (sub_le_self (2 + r) (Nat.cast_nonneg k))
    ((divSchrodClassical (fun _ ↦ 1) (fun _ ↦ (2 * π) ^ 2)
      contDiff_const contDiff_const).toSymbol.sharpTerm a k)

private lemma coefficient_bessStep_eq_zero_of_notMem {n : ℕ} {r : ℝ}
    {K : Set (CoordinateSpace n)} (hK : IsClosed K)
    {a : Symbol n ℂ ℂ r} (haK : ∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0)
    {x : CoordinateSpace n} (hx : x ∉ K) (ξ : CoordinateSpace n) :
    (bessStep a).coefficient (x, ξ) = 0 := by
  unfold bessStep
  rw [Symbol.coefficient_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Symbol.coefficient_inclusion, Symbol.coefficient_sharpTerm]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ ↦ ?_)
  have hzero : ∀ᶠ y in 𝓝 x, ∀ η, a.coefficient (y, η) = 0 := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy η
    exact haK y hy η
  rw [TauCeti.mixedDeriv_eq_zero_of_eventually hzero _ _, ContinuousLinearMap.comp_zero]

private lemma bessDiffOp_quantizeSchwartz_eq {n : ℕ} {r : ℝ}
    (a : Symbol n ℂ ℂ r) (ha : a.HasCompactSpatialSupport)
    (hb : (bessStep a).HasCompactSpatialSupport) (v : 𝓢(CoordinateSpace n, ℂ)) :
    bessDiffOp (quantizeSchwartz a ha v) (hasCompactSupport_quantizeSchwartz a ha v) =
      quantizeSchwartz (bessStep a) hb v := by
  ext x
  rw [bessDiffOp, quantizeSchwartz_apply, divSchrodApplySchwartz_quantizeSchwartzValue_eq]
  rfl

private lemma seminorm_sum_le' {n : ℕ} {m : ℝ} {ι : Type*}
    (K : Compacts (CoordinateSpace n)) (α β : List (Fin n))
    (s : Finset ι) (f : ι → Symbol n ℂ ℂ m) :
    Symbol.seminorm K α β (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Symbol.seminorm K α β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add (Symbol.seminorm K α β) (f a) (∑ i ∈ s, f i)).trans (by linarith)

private lemma exists_seminorm_bessStep_le {n : ℕ} (r : ℝ) (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) :
    ∃ (t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ a : Symbol n ℂ ℂ r,
        Symbol.seminorm K α β (bessStep a) ≤ C * ∑ p ∈ t, Symbol.seminorm K p.1 p.2 a := by
  classical
  let P := (divSchrodClassical (n := n) (fun _ ↦ 1) (fun _ ↦ (2 * π) ^ 2)
    contDiff_const contDiff_const).toSymbol
  choose t₁ t₂ C hC0 hC using fun k : ℕ ↦ exists_seminorm_sharpTerm_le k 2 r K α β
  let t : Finset (List (Fin n) × List (Fin n)) := (Finset.range 3).biUnion t₂
  let Ctot : ℝ := ∑ k ∈ Finset.range 3, C k * ∑ p ∈ t₁ k, Symbol.seminorm K p.1 p.2 P
  have hCtot0 : 0 ≤ Ctot := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (hC0 k) (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
  refine ⟨t, Ctot, hCtot0, fun a ↦ ?_⟩
  unfold bessStep
  refine (seminorm_sum_le' K α β _ _).trans ?_
  calc ∑ k ∈ Finset.range 3, Symbol.seminorm K α β
          (Symbol.inclusion (sub_le_self (2 + r) (Nat.cast_nonneg k)) (P.sharpTerm a k))
      ≤ ∑ k ∈ Finset.range 3, Symbol.seminorm K α β (P.sharpTerm a k) :=
        Finset.sum_le_sum fun k _ ↦ Symbol.seminorm_inclusion_le _ K α β _
    _ ≤ ∑ k ∈ Finset.range 3,
          (C k * ∑ p ∈ t₁ k, Symbol.seminorm K p.1 p.2 P) *
            ∑ q ∈ t₂ k, Symbol.seminorm K q.1 q.2 a :=
        Finset.sum_le_sum fun k _ ↦ hC k P a
    _ ≤ ∑ k ∈ Finset.range 3,
          (C k * ∑ p ∈ t₁ k, Symbol.seminorm K p.1 p.2 P) *
            ∑ q ∈ t, Symbol.seminorm K q.1 q.2 a := by
        refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem t₂ hk)
            fun _ _ _ ↦ apply_nonneg _ _)
          (mul_nonneg (hC0 k) (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _))
    _ = Ctot * ∑ q ∈ t, Symbol.seminorm K q.1 q.2 a := by rw [← Finset.sum_mul]

private lemma exists_sum_seminorm_bessStep_le {n : ℕ} (r : ℝ) (K : Compacts (CoordinateSpace n))
    (s : Finset (List (Fin n) × List (Fin n))) :
    ∃ (t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ a : Symbol n ℂ ℂ r,
        ∑ p ∈ s, Symbol.seminorm K p.1 p.2 (bessStep a) ≤
          C * ∑ q ∈ t, Symbol.seminorm K q.1 q.2 a := by
  classical
  choose tp Cp hCp0 hCp using fun p : List (Fin n) × List (Fin n) ↦
    exists_seminorm_bessStep_le r K p.1 p.2
  let t : Finset (List (Fin n) × List (Fin n)) := s.biUnion tp
  let C : ℝ := ∑ p ∈ s, Cp p
  refine ⟨t, C, Finset.sum_nonneg fun p _ ↦ hCp0 p, fun a ↦ ?_⟩
  calc ∑ p ∈ s, Symbol.seminorm K p.1 p.2 (bessStep a)
      ≤ ∑ p ∈ s, Cp p * ∑ q ∈ tp p, Symbol.seminorm K q.1 q.2 a :=
        Finset.sum_le_sum fun p _ ↦ hCp p a
    _ ≤ ∑ p ∈ s, Cp p * ∑ q ∈ t, Symbol.seminorm K q.1 q.2 a :=
        Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem tp hp)
            fun _ _ _ ↦ apply_nonneg _ _) (hCp0 p)
    _ = C * ∑ q ∈ t, Symbol.seminorm K q.1 q.2 a := by rw [← Finset.sum_mul]

private lemma exists_norm_H2k_quantizeSchwartz_smulLeftCLM_le {n : ℕ} (M : ℕ)
    (K_a K_ψ : Compacts (CoordinateSpace n)) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ x ∈ K_a, ∀ y ∈ K_ψ, δ ≤ ‖x - y‖)
    (ψ : 𝓢(CoordinateSpace n, ℂ)) (hψ : ∀ y ∉ K_ψ, ψ y = 0) :
    ∀ (k : ℕ) (r : ℝ),
      ∃ (t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
        ∀ (a : Symbol n ℂ ℂ r) (ha : a.HasCompactSpatialSupport),
          (∀ x ∉ K_a, ∀ ξ, a.coefficient (x, ξ) = 0) →
          ∀ u : 𝓢(CoordinateSpace n, ℂ),
            ‖SchwartzMap.toBesselPotentialSpaceCLM ((2 * k : ℕ) : ℝ) 2
                (quantizeSchwartz a ha
                  (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u))‖ ≤
              C * (∑ p ∈ t, Symbol.seminorm K_a p.1 p.2 a) *
                ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖
  | 0, r => by
    classical
    obtain ⟨t₀, C, hC0, hbound⟩ :=
      exists_norm_toLp_quantizeSchwartzValue_smulLeftCLM_le M r K_a K_ψ δ hδ hdist ψ hψ
    let t : Finset (List (Fin n) × List (Fin n)) := t₀.image fun α ↦ ([], α)
    refine ⟨t, C, hC0, fun a ha haK u ↦ ?_⟩
    obtain ⟨ha', hb⟩ := hbound a haK u
    have hsum : ∑ p ∈ t, Symbol.seminorm K_a p.1 p.2 a =
        ∑ α ∈ t₀, Symbol.seminorm K_a [] α a := by
      dsimp only [t]
      rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2]
    rw [hsum, Nat.mul_zero, Nat.cast_zero, ← BesselPotentialSpace.norm_toLp_eq,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    have hLp : (quantizeSchwartz a ha
          (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u)).toLp 2
            (volume : Measure (CoordinateSpace n)) =
        (ha'.memLp_quantizeSchwartzValue
          (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u) 2).toLp _ := by
      apply Lp.ext
      filter_upwards [SchwartzMap.coeFn_toLp (quantizeSchwartz a ha
          (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u)) 2
          (volume : Measure (CoordinateSpace n)),
        MemLp.coeFn_toLp (ha'.memLp_quantizeSchwartzValue
          (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u) 2)] with x hx₁ hx₂
      rw [hx₁, hx₂, quantizeSchwartz_apply]
    rw [hLp]
    exact hb
  | k + 1, r => by
    obtain ⟨t₁, C₁, hC₁0, ih⟩ :=
      exists_norm_H2k_quantizeSchwartz_smulLeftCLM_le M K_a K_ψ hδ hdist ψ hψ k (2 + r)
    obtain ⟨t, C₂, hC₂0, hstep⟩ := exists_sum_seminorm_bessStep_le r K_a t₁
    have h2pi_inv : 0 ≤ ((2 * π) ^ 2)⁻¹ := by positivity
    refine ⟨t, ((2 * π) ^ 2)⁻¹ * C₁ * C₂, mul_nonneg (mul_nonneg h2pi_inv hC₁0) hC₂0,
      fun a ha haK u ↦ ?_⟩
    have hbK : ∀ x ∉ K_a, ∀ ξ, (bessStep a).coefficient (x, ξ) = 0 :=
      fun x hx ξ ↦ coefficient_bessStep_eq_zero_of_notMem K_a.isCompact.isClosed haK hx ξ
    have hb_supp : (bessStep a).HasCompactSpatialSupport :=
      Symbol.hasCompactSpatialSupport_iff.2 ⟨K_a, K_a.isCompact, hbK⟩
    let v := SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u
    have hcast : ((2 * (k + 1) : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) + 2 := by push_cast; ring
    have hnorm_step :
        ‖SchwartzMap.toBesselPotentialSpaceCLM ((2 * (k + 1) : ℕ) : ℝ) 2
            (quantizeSchwartz a ha v)‖ =
          ((2 * π) ^ 2)⁻¹ * ‖SchwartzMap.toBesselPotentialSpaceCLM ((2 * k : ℕ) : ℝ) 2
            (quantizeSchwartz (bessStep a) hb_supp v)‖ := by
      have heq : ‖SchwartzMap.toBesselPotentialSpaceCLM ((2 * (k + 1) : ℕ) : ℝ) 2
            (quantizeSchwartz a ha v)‖ =
          ‖SchwartzMap.toBesselPotentialSpaceCLM (((2 * k : ℕ) : ℝ) + 2) 2
            (quantizeSchwartz a ha v)‖ := by
        rw [hcast]
      rw [heq, norm_toBesselPotentialSpaceCLM_add_two_eq ((2 * k : ℕ) : ℝ) _
        (hasCompactSupport_quantizeSchwartz a ha v),
        bessDiffOp_quantizeSchwartz_eq a ha hb_supp v]
    rw [hnorm_step]
    calc ((2 * π) ^ 2)⁻¹ * ‖SchwartzMap.toBesselPotentialSpaceCLM ((2 * k : ℕ) : ℝ) 2
            (quantizeSchwartz (bessStep a) hb_supp v)‖
        ≤ ((2 * π) ^ 2)⁻¹ * (C₁ * (∑ p ∈ t₁, Symbol.seminorm K_a p.1 p.2 (bessStep a)) *
            ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖) := by
          gcongr; exact ih (bessStep a) hb_supp hbK u
      _ ≤ ((2 * π) ^ 2)⁻¹ * (C₁ * (C₂ * ∑ q ∈ t, Symbol.seminorm K_a q.1 q.2 a) *
            ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖) := by
          gcongr; exact hstep a
      _ = (((2 * π) ^ 2)⁻¹ * C₁ * C₂) * (∑ q ∈ t, Symbol.seminorm K_a q.1 q.2 a) *
            ‖SchwartzMap.toBesselPotentialSpaceCLM (-(M : ℝ)) 2 u‖ := by ring

/-- Quantitative two-sided $H^{-M} \to H^N$ smoothing bound for `Op_0(a) ∘ M_ψ` when the spatial
supports `K_a` and `K_ψ` are separated by `δ > 0`. -/
theorem exists_isSmoothingH0Op_disjoint_support_HN {n : ℕ} {m : ℝ} (hm : m ≤ 0)
    (K_a K_ψ : Compacts (CoordinateSpace n)) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ x ∈ K_a, ∀ y ∈ K_ψ, δ ≤ ‖x - y‖)
    (ψ : 𝓢(CoordinateSpace n, ℂ)) (hψ : ∀ y ∉ K_ψ, ψ y = 0) (M N : ℕ) :
    ∃ (t : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n ℂ ℂ m) (ha : a.HasCompactSpatialSupport),
        (∀ x ∉ K_a, ∀ ξ, a.coefficient (x, ξ) = 0) →
        ∃ R_MN : H^{(-(M : ℝ))}(CoordinateSpace n, ℂ) →L[ℂ] H^{(N : ℝ)}(CoordinateSpace n, ℂ),
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
              a.quantizeSobolev ha 0 ∘L BesselPotentialSpace.smulLeftCLM 0 ψ =
            BesselPotentialSpace.inclusion (Nat.cast_nonneg N) ∘L R_MN ∘L
              BesselPotentialSpace.inclusion (by linarith : -(M : ℝ) ≤ 0) ∧
          ‖R_MN‖ ≤ C * ∑ p ∈ t, Symbol.seminorm K_a p.1 p.2 a := by
  let k : ℕ := (N + 1) / 2
  have hNk : (N : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ 2 * ((N + 1) / 2) by omega)
  obtain ⟨t, C, hC0, hbound⟩ :=
    exists_norm_H2k_quantizeSchwartz_smulLeftCLM_le M K_a K_ψ hδ hdist ψ hψ k m
  refine ⟨t, C, hC0, fun a ha haK ↦ ?_⟩
  let ιM := SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ) (-(M : ℝ)) 2
  let ιN := SchwartzMap.toBesselPotentialSpaceCLM (E := CoordinateSpace n) (F := ℂ) (N : ℝ) 2
  let L : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] H^{(N : ℝ)}(CoordinateSpace n, ℂ) :=
    { toFun := fun u ↦ ιN (quantizeSchwartz a ha
        (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u))
      map_add' := fun u₁ u₂ ↦ by
        rw [← map_add ιN]
        refine congrArg ιN ?_
        rw [map_add]
        ext x
        rw [add_apply, quantizeSchwartz_apply, quantizeSchwartz_apply, quantizeSchwartz_apply]
        obtain ⟨C', _, hC'⟩ := a.exists_bound_coefficient_slice x
        exact quantizeSchwartzValue_add_right
          (a.continuous_coefficient_slice x).aestronglyMeasurable hC' _ _
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← map_smul ιN]
        refine congrArg ιN ?_
        rw [map_smul]
        ext x
        rw [smul_apply, quantizeSchwartz_apply, quantizeSchwartz_apply]
        exact quantizeSchwartzValue_smul_right c _ }
  let K_sym : ℝ := C * ∑ p ∈ t, Symbol.seminorm K_a p.1 p.2 a
  have hKsym0 : 0 ≤ K_sym := mul_nonneg hC0 (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
  have hL_norm : ∀ u : 𝓢(CoordinateSpace n, ℂ), ‖L u‖ ≤ K_sym * ‖ιM u‖ := fun u ↦ by
    change ‖ιN (quantizeSchwartz a ha
        (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u))‖ ≤ K_sym * ‖ιM u‖
    rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hNk]
    exact (BesselPotentialSpace.norm_inclusion_apply_le hNk _).trans (hbound a ha haK u)
  have hdense : DenseRange ιM.toLinearMap :=
    SchwartzMap.denseRange_toBesselPotentialSpaceCLM (-(M : ℝ)) ENNReal.ofNat_ne_top
  let R_MN := L.extendOfNorm ιM.toLinearMap
  refine ⟨R_MN, ?_, LinearMap.opNorm_extendOfNorm_le hdense hKsym0 hL_norm⟩
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  have hsmul : BesselPotentialSpace.smulLeftCLM (F := ℂ) 0 ψ
      (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM 0 2
        (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u) := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_smulLeftCLM,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
  have hExt : R_MN (ιM u) = L u := LinearMap.extendOfNorm_eq hdense ⟨K_sym, hL_norm⟩ u
  simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM, hsmul,
    Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
  change _ = (R_MN (ιM u)).toDistr φ
  rw [hExt]
  change _ = (ιN (quantizeSchwartz a ha
    (SchwartzMap.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ) u))).toDistr φ
  rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toTemperedDistributionCLM_apply_apply (μ := volume) _ φ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [quantizeSchwartz_apply]

end QuantitativeFactorization

end Papers.arxiv_2605_20004
