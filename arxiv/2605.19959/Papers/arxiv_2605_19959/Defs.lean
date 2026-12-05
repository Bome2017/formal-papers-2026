module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Kamkari, Mohammad Sina Nabizadeh,
   Justin Solomon, "Learning Orthonormal Bases for Function Spaces", arXiv:2605.19959 (v1),
   https://arxiv.org/abs/2605.19959. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions for Learning Orthonormal Bases in Function Spaces

This module defines the canonical operator-theoretic objects used throughout the formalization of
Kamkari, Nabizadeh, and Solomon (`arXiv:2605.19959v1`), built directly on `Mathlib`, `TauCeti`,
and `PaperLib` Hilbert-space and operator-ideal carriers:

1. **Skew-adjoint and rank-2 skew-adjoint generators**:
   `IsSkewAdjoint`, `rankTwoSkewKernel`, `IsRankTwoSkewGenerator`, `rankTwoSkewOp`,
   `integralKernel_adjoint_eq`, `isSkewAdjoint_of_antisymm_kernel`,
   `isHilbertSchmidt_iff_adjoint_comp_mem_traceClass`, and `sq_hilbertSchmidtNorm_eq_operatorTrace`.
2. **Lie ODE propagator and Hilbert–Schmidt orthogonal group**:
   `lieOdeFlow` (via `TauCeti.dysonSeriesLeft`), `hasDerivAt_adjoint_mul_lieOdeFlow`,
   `soHS` (Definition 1, $\mathcal{SO}(HS)$), `soFin` (Definition 2, $\mathcal{SO}(\mathrm{fin})$),
   and `rankTwoReachableSet` ($\mathcal{Q}_T$).
3. **Variational diagonalization objective**:
   `variationalDiagObjective` for trace-class positive semidefinite operators.

## Main declarations

- `Papers.«arxiv-2605.19959».IsSkewAdjoint`, `Papers.«arxiv-2605.19959».IsRankTwoSkewGenerator`,
  `Papers.«arxiv-2605.19959».rankTwoSkewOp`, `Papers.«arxiv-2605.19959».rankTwoSkewKernel`,
  `Papers.«arxiv-2605.19959».integralKernel_adjoint_eq`,
  `Papers.«arxiv-2605.19959».isSkewAdjoint_of_antisymm_kernel`,
  `Papers.«arxiv-2605.19959».isHilbertSchmidt_iff_adjoint_comp_mem_traceClass`,
  `Papers.«arxiv-2605.19959».sq_hilbertSchmidtNorm_eq_operatorTrace`
- `Papers.«arxiv-2605.19959».lieOdeFlow`, `Papers.«arxiv-2605.19959».lieOdeFlow_mem_unitary`,
  `Papers.«arxiv-2605.19959».hasDerivAt_adjoint_mul_lieOdeFlow`,
  `Papers.«arxiv-2605.19959».inner_lieOdeFlow`, `Papers.«arxiv-2605.19959».norm_lieOdeFlow`
- `Papers.«arxiv-2605.19959».soHS`, `Papers.«arxiv-2605.19959».soFin`,
  `Papers.«arxiv-2605.19959».rankTwoReachableSet`
- `Papers.«arxiv-2605.19959».variationalDiagObjective`

## Source correspondence

- `neurips_sections/math_setup.tex` (`\label{sec:math_setup}`, Eqs. 1–4, Definition 1):
  `IsSkewAdjoint`, `integralKernel_adjoint_eq`, `isSkewAdjoint_of_antisymm_kernel`,
  `isHilbertSchmidt_iff_adjoint_comp_mem_traceClass`, `sq_hilbertSchmidtNorm_eq_operatorTrace`,
  `lieOdeFlow`, `hasDerivAt_adjoint_mul_lieOdeFlow`, `inner_lieOdeFlow`, `soHS`,
  `mem_soHS_iff_exists_ode`.
- `neurips_sections/theory1.tex` (`\label{sec:so-inf}`, Eqs. 5–6, Theorem 1):
  `rankTwoSkewKernel`, `IsRankTwoSkewGenerator`, `rankTwoReachableSet`.
- `appendix/existence_proof.tex` (`\label{appx:theorem1-proof}`, Eqs. 16–17, Definition 2):
  `rankTwoSkewOp`, `soFin`.
- `neurips_sections/theory2.tex` (`\label{sec:variational}`, Eq. 7, Theorem 2):
  `variationalDiagObjective`.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace lp

namespace Papers.arxiv_2605_19959

/-! ### Skew-adjoint and rank-2 integral/operator generators -/

section SkewAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded linear operator `K : H →L[ℝ] H` is **skew-adjoint** if `K† = -K`. -/
def IsSkewAdjoint (K : H →L[ℝ] H) : Prop :=
  ContinuousLinearMap.adjoint K = -K

/-- Definitional expansion of `IsSkewAdjoint`. -/
theorem isSkewAdjoint_def (K : H →L[ℝ] H) :
    IsSkewAdjoint K = (ContinuousLinearMap.adjoint K = -K) := by
  unfold IsSkewAdjoint; rfl

/-- Characterization of `IsSkewAdjoint` via inner products `⟪K x, y⟫ = -⟪x, K y⟫`. -/
@[simp, grind =]
theorem isSkewAdjoint_iff_inner (K : H →L[ℝ] H) :
    IsSkewAdjoint K ↔ ∀ x y : H, ⟪K x, y⟫_ℝ = -⟪x, K y⟫_ℝ := by
  rw [isSkewAdjoint_def, @eq_comm _ (ContinuousLinearMap.adjoint K) (-K),
    ContinuousLinearMap.eq_adjoint_iff]
  constructor
  · intro h x y
    have hxy := h y x
    rw [neg_apply, inner_neg_left] at hxy
    linarith [real_inner_comm (K y) x, real_inner_comm y (K x)]
  · intro h x y
    rw [neg_apply, inner_neg_left, h x y, neg_neg]

/-- The zero operator is skew-adjoint. -/
theorem isSkewAdjoint_zero : IsSkewAdjoint (0 : H →L[ℝ] H) := by
  unfold IsSkewAdjoint
  simp

/-- Negation preserves skew-adjointness. -/
theorem IsSkewAdjoint.neg {K : H →L[ℝ] H} (hK : IsSkewAdjoint K) : IsSkewAdjoint (-K) := by
  rw [isSkewAdjoint_def] at hK ⊢
  simp [hK]

/-- Addition preserves skew-adjointness. -/
theorem IsSkewAdjoint.add {K₁ K₂ : H →L[ℝ] H} (h₁ : IsSkewAdjoint K₁) (h₂ : IsSkewAdjoint K₂) :
    IsSkewAdjoint (K₁ + K₂) := by
  rw [isSkewAdjoint_def] at h₁ h₂ ⊢
  simp [h₁, h₂, add_comm]

/-- Subtraction preserves skew-adjointness. -/
theorem IsSkewAdjoint.sub {K₁ K₂ : H →L[ℝ] H} (h₁ : IsSkewAdjoint K₁) (h₂ : IsSkewAdjoint K₂) :
    IsSkewAdjoint (K₁ - K₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Real scalar multiplication preserves skew-adjointness. -/
theorem IsSkewAdjoint.smul {K : H →L[ℝ] H} (hK : IsSkewAdjoint K) (c : ℝ) :
    IsSkewAdjoint (c • K) := by
  rw [isSkewAdjoint_def] at hK ⊢
  simp [hK]

/-- Inner product diagonal vanishing `⟪K x, x⟫ = 0` for skew-adjoint operators. -/
theorem IsSkewAdjoint.inner_self_eq_zero {K : H →L[ℝ] H} (hK : IsSkewAdjoint K) (x : H) :
    ⟪K x, x⟫_ℝ = 0 := by
  have h := (isSkewAdjoint_iff_inner K).mp hK x x
  have hcomm := real_inner_comm x (K x)
  linarith

end SkewAdjoint

section RankTwo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The elementary rank-2 skew-adjoint operator `u ⊗ v - v ⊗ u` acting as
`z ↦ ⟪v, z⟫ • u - ⟪u, z⟫ • v`. -/
noncomputable def rankTwoSkewOp (u v : H) : H →L[ℝ] H :=
  InnerProductSpace.rankOne ℝ u v - InnerProductSpace.rankOne ℝ v u

/-- Definitional expansion of `rankTwoSkewOp`. -/
theorem rankTwoSkewOp_def (u v : H) :
    rankTwoSkewOp u v = InnerProductSpace.rankOne ℝ u v - InnerProductSpace.rankOne ℝ v u := by
  unfold rankTwoSkewOp; rfl

/-- Pointwise evaluation of `rankTwoSkewOp u v`. -/
@[simp, grind =]
theorem rankTwoSkewOp_apply (u v z : H) :
    rankTwoSkewOp u v z = ⟪v, z⟫_ℝ • u - ⟪u, z⟫_ℝ • v := by
  simp [rankTwoSkewOp_def, InnerProductSpace.rankOne_apply]

/-- `rankTwoSkewOp u v` is skew-adjoint. -/
theorem isSkewAdjoint_rankTwoSkewOp [CompleteSpace H] (u v : H) :
    IsSkewAdjoint (rankTwoSkewOp u v) := by
  rw [isSkewAdjoint_def, rankTwoSkewOp_def]
  simp

private lemma isHilbertSchmidt_rankOne [CompleteSpace H] (u v : H) :
    (InnerProductSpace.rankOne ℝ u v).IsHilbertSchmidt := by
  let b := (exists_hilbertBasis ℝ H).choose_spec.choose
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hsum : Summable fun i ↦ ‖⟪v, b i⟫_ℝ‖ ^ 2 := by
    have h0 := b.summable_inner_mul_inner v v
    refine h0.congr fun i ↦ ?_
    rw [real_inner_comm (b i) v, Real.norm_eq_abs, sq_abs, sq]
  have htsum : (∑' i, ‖InnerProductSpace.rankOne ℝ u v (b i)‖ₑ ^ 2) =
      ENNReal.ofReal (∑' i, ‖⟪v, b i⟫_ℝ‖ ^ 2 * ‖u‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Summable.mul_right (‖u‖ ^ 2) hsum)]
    congr 1; ext i
    rw [InnerProductSpace.rankOne_apply, eNorm_smul, mul_pow,
      ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
  rw [htsum]
  exact ENNReal.ofReal_ne_top

/-- `rankTwoSkewOp u v` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_rankTwoSkewOp [CompleteSpace H] (u v : H) :
    (rankTwoSkewOp u v).IsHilbertSchmidt := by
  rw [rankTwoSkewOp_def]
  exact (isHilbertSchmidt_rankOne u v).sub (isHilbertSchmidt_rankOne v u)

/-- A bounded operator `K : H →L[ℝ] H` is a **rank-2 skew-adjoint generator** if it has the
wedge form `u ⊗ v - v ⊗ u` for some `u, v : H`. -/
def IsRankTwoSkewGenerator (K : H →L[ℝ] H) : Prop :=
  ∃ u v : H, K = rankTwoSkewOp u v

/-- Definitional expansion of `IsRankTwoSkewGenerator`. -/
theorem isRankTwoSkewGenerator_def (K : H →L[ℝ] H) :
    IsRankTwoSkewGenerator K = ∃ u v : H, K = rankTwoSkewOp u v := by
  unfold IsRankTwoSkewGenerator; rfl

/-- `rankTwoSkewOp u v` is a rank-2 skew-adjoint generator. -/
theorem isRankTwoSkewGenerator_rankTwoSkewOp (u v : H) :
    IsRankTwoSkewGenerator (rankTwoSkewOp u v) := by
  rw [isRankTwoSkewGenerator_def]
  exact ⟨u, v, rfl⟩

/-- The zero operator is a rank-2 skew-adjoint generator (`0 ⊗ 0 - 0 ⊗ 0`). -/
theorem isRankTwoSkewGenerator_zero : IsRankTwoSkewGenerator (0 : H →L[ℝ] H) := by
  rw [isRankTwoSkewGenerator_def]
  exact ⟨0, 0, by ext; simp⟩

/-- Every rank-2 skew-adjoint generator is skew-adjoint. -/
theorem IsRankTwoSkewGenerator.isSkewAdjoint [CompleteSpace H] {K : H →L[ℝ] H}
    (hK : IsRankTwoSkewGenerator K) : IsSkewAdjoint K := by
  rw [isRankTwoSkewGenerator_def] at hK
  rcases hK with ⟨u, v, rfl⟩
  exact isSkewAdjoint_rankTwoSkewOp u v

/-- Every rank-2 skew-adjoint generator is Hilbert–Schmidt. -/
theorem IsRankTwoSkewGenerator.isHilbertSchmidt [CompleteSpace H] {K : H →L[ℝ] H}
    (hK : IsRankTwoSkewGenerator K) : K.IsHilbertSchmidt := by
  rw [isRankTwoSkewGenerator_def] at hK
  rcases hK with ⟨u, v, rfl⟩
  exact isHilbertSchmidt_rankTwoSkewOp u v

/-- **Hilbert–Schmidt / trace-class characterization (`neurips_sections/math_setup.tex`, Eq. 2)**:
a bounded operator `A : H →L[ℝ] H` is Hilbert–Schmidt if and only if `A† ∘L A` is trace-class. -/
theorem isHilbertSchmidt_iff_adjoint_comp_mem_traceClass [CompleteSpace H] (A : H →L[ℝ] H) :
    A.IsHilbertSchmidt ↔
      ContinuousLinearMap.adjoint A ∘L A ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
  constructor
  · exact fun hA ↦ hA.adjoint.comp_mem_traceClass hA
  · intro htr
    let b := (exists_hilbertBasis ℝ H).choose_spec.choose
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
      ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have hsum : Summable fun i ↦ ‖A (b i)‖ ^ 2 := by
      refine (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass htr b).congr
        fun i ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
    rw [show (∑' i, ‖A (b i)‖ₑ ^ 2) = ENNReal.ofReal (∑' i, ‖A (b i)‖ ^ 2) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
      congr 1; ext i; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]]
    exact ENNReal.ofReal_ne_top

/-- **Hilbert–Schmidt squared-norm trace identity (`neurips_sections/math_setup.tex`, Eq. 2)**:
for any Hilbert–Schmidt `A : H →L[ℝ] H` and Hilbert basis `φ : HilbertBasis ι ℝ H`,
`‖A‖_HS^2 = ∑' i, ‖A (φ i)‖^2 = ∑' i, ⟪φ i, (A† ∘L A) (φ i)⟫ = (A† ∘L A).operatorTrace`. -/
theorem sq_hilbertSchmidtNorm_eq_operatorTrace [CompleteSpace H] {ι : Type*}
    {A : H →L[ℝ] H} (hA : A.IsHilbertSchmidt) (φ : HilbertBasis ι ℝ H) :
    A.hilbertSchmidtNorm ^ 2 = (∑' i, ‖A (φ i)‖ ^ 2) ∧
      (∑' i, ‖A (φ i)‖ ^ 2) = (∑' i, ⟪φ i, (ContinuousLinearMap.adjoint A ∘L A) (φ i)⟫_ℝ) ∧
      (∑' i, ⟪φ i, (ContinuousLinearMap.adjoint A ∘L A) (φ i)⟫_ℝ) =
        (ContinuousLinearMap.adjoint A ∘L A).operatorTrace := by
  refine ⟨(hA.tsum_norm_sq_apply φ).symm, tsum_congr fun i ↦ ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  · rw [ContinuousLinearMap.tsum_inner_adjoint_comp_eq_hilbertSchmidtInner hA hA φ,
      ContinuousLinearMap.operatorTrace_adjoint_comp]

end RankTwo

/-! ### Rank-2 skew-adjoint integral kernels on $L^2(\Omega, \mu)$ -/

section Kernels

/-- **Integral-kernel adjoint identity (`neurips_sections/math_setup.tex`, Eq. 1)**: if bounded
operators `A, B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` act via integration against `k(x, y)` and the swapped
kernel `k(y, x)` respectively, then `ContinuousLinearMap.adjoint A = B`. -/
theorem integralKernel_adjoint_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {k : Ω × Ω → ℝ} {A B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hk_int : ∀ f g : Lp ℝ 2 μ, Integrable (fun p : Ω × Ω ↦ f p.1 * (k p * g p.2)) (μ.prod μ))
    (hA : ∀ g : Lp ℝ 2 μ, ⇑(A g) =ᵐ[μ] fun x ↦ ∫ y, k (x, y) * g y ∂μ)
    (hB : ∀ f : Lp ℝ 2 μ, ⇑(B f) =ᵐ[μ] fun y ↦ ∫ x, k (x, y) * f x ∂μ) :
    ContinuousLinearMap.adjoint A = B := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  have hlhs : ⟪B f, g⟫_ℝ = ∫ y, (∫ x, f x * (k (x, y) * g y) ∂μ) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hB f] with y hy
    simp only [RCLike.inner_apply, conj_trivial, hy]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hrhs : ⟪f, A g⟫_ℝ = ∫ x, (∫ y, f x * (k (x, y) * g y) ∂μ) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hA g] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx]
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  rw [hlhs, hrhs, ← integral_prod_symm _ (hk_int f g), integral_prod _ (hk_int f g)]

/-- **Skew-adjointness from antisymmetric integral kernel (`neurips_sections/math_setup.tex`,
Eq. 1)**: if `k(x, y) = -k(y, x)` everywhere, the induced integral operator `A` is skew-adjoint. -/
theorem isSkewAdjoint_of_antisymm_kernel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {k : Ω × Ω → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hk_anti : ∀ x y : Ω, k (x, y) = -k (y, x))
    (hk_int : ∀ f g : Lp ℝ 2 μ, Integrable (fun p : Ω × Ω ↦ f p.1 * (k p * g p.2)) (μ.prod μ))
    (hA : ∀ g : Lp ℝ 2 μ, ⇑(A g) =ᵐ[μ] fun x ↦ ∫ y, k (x, y) * g y ∂μ) :
    IsSkewAdjoint A := by
  rw [isSkewAdjoint_def]
  refine integralKernel_adjoint_eq hk_int hA fun f ↦ ?_
  filter_upwards [Lp.coeFn_neg (A f), hA f] with y hneg hy
  rw [neg_apply, hneg, Pi.neg_apply, hy, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hk_anti x y]; ring)

/-- The skew-symmetric rank-2 integral kernel
`K[x, y] = u₁(x) u₂(y) - u₂(x) u₁(y)` induced by two functions `u₁, u₂ : Ω → ℝ`. -/
def rankTwoSkewKernel {Ω : Type*} (u₁ u₂ : Ω → ℝ) (x y : Ω) : ℝ :=
  u₁ x * u₂ y - u₂ x * u₁ y

/-- Definitional expansion of `rankTwoSkewKernel`. -/
theorem rankTwoSkewKernel_def {Ω : Type*} (u₁ u₂ : Ω → ℝ) (x y : Ω) :
    rankTwoSkewKernel u₁ u₂ x y = u₁ x * u₂ y - u₂ x * u₁ y := by
  unfold rankTwoSkewKernel; rfl

/-- Antisymmetry `K[x, y] = -K[y, x]` of `rankTwoSkewKernel`. -/
theorem rankTwoSkewKernel_swap {Ω : Type*} (u₁ u₂ : Ω → ℝ) (x y : Ω) :
    rankTwoSkewKernel u₁ u₂ x y = -rankTwoSkewKernel u₁ u₂ y x := by
  simp only [rankTwoSkewKernel_def]
  ring

/-- On $H = L^2(\Omega, \mu)$, `rankTwoSkewOp u₁ u₂` acts via integration against
`rankTwoSkewKernel u₁ u₂`. -/
theorem rankTwoSkewOp_l2_ae_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (u₁ u₂ f : Lp ℝ 2 μ) :
    ⇑(rankTwoSkewOp u₁ u₂ f) =ᵐ[μ]
      fun x ↦ ∫ y, rankTwoSkewKernel u₁ u₂ x y * f y ∂μ := by
  filter_upwards [Lp.coeFn_sub (⟪u₂, f⟫_ℝ • u₁) (⟪u₁, f⟫_ℝ • u₂),
    Lp.coeFn_smul ⟪u₂, f⟫_ℝ u₁, Lp.coeFn_smul ⟪u₁, f⟫_ℝ u₂] with x hx h1 h2
  rw [rankTwoSkewOp_apply, hx, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, L2.inner_def, L2.inner_def]
  have hint1 : Integrable (fun y ↦ u₂ y * f y) μ := by
    have h := L2.integrable_inner (𝕜 := ℝ) u₂ f
    refine h.congr (ae_of_all _ fun y ↦ ?_)
    simp [RCLike.inner_apply, mul_comm]
  have hint2 : Integrable (fun y ↦ u₁ y * f y) μ := by
    have h := L2.integrable_inner (𝕜 := ℝ) u₁ f
    refine h.congr (ae_of_all _ fun y ↦ ?_)
    simp [RCLike.inner_apply, mul_comm]
  have hsub : ∫ y, rankTwoSkewKernel u₁ u₂ x y * f y ∂μ =
      (∫ y, u₁ x * (u₂ y * f y) ∂μ) - (∫ y, u₂ x * (u₁ y * f y) ∂μ) := by
    simp only [rankTwoSkewKernel_def, sub_mul, mul_assoc]
    exact integral_sub (hint1.const_mul (u₁ x)) (hint2.const_mul (u₂ x))
  rw [hsub, integral_const_mul, integral_const_mul]
  simp only [RCLike.inner_apply, conj_trivial]
  have hi2 : (∫ y, f y * u₂ y ∂μ) = ∫ y, u₂ y * f y ∂μ :=
    integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
  have hi1 : (∫ y, f y * u₁ y ∂μ) = ∫ y, u₁ y * f y ∂μ :=
    integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
  rw [hi2, hi1]
  ring

end Kernels

/-! ### Lie ODE flow, $\mathcal{SO}(HS)$, $\mathcal{SO}(\mathrm{fin})$, and $\mathcal{Q}_T$ -/

section LieFlow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The fundamental operator flow $Q(t)$ solving $\frac{d}{dt} Q(t) = K(t) Q(t)$, $Q(0) = I$,
implemented via the left Dyson series `TauCeti.dysonSeriesLeft K t`. -/
noncomputable def lieOdeFlow (K : ℝ → H →L[ℝ] H) (t : ℝ) : H →L[ℝ] H :=
  TauCeti.dysonSeriesLeft K t

/-- Definitional expansion of `lieOdeFlow`. -/
theorem lieOdeFlow_def (K : ℝ → H →L[ℝ] H) (t : ℝ) :
    lieOdeFlow K t = TauCeti.dysonSeriesLeft K t := by
  unfold lieOdeFlow; rfl

/-- Initial condition `lieOdeFlow K 0 = 1`. -/
@[simp]
theorem lieOdeFlow_zero (K : ℝ → H →L[ℝ] H) : lieOdeFlow K 0 = 1 := by
  rw [lieOdeFlow_def, TauCeti.dysonSeriesLeft_zero]

/-- Differential equation `HasDerivAt (lieOdeFlow K) (K t * lieOdeFlow K t) t` for continuous
generator paths `K`. -/
theorem hasDerivAt_lieOdeFlow [CompleteSpace H] {K : ℝ → H →L[ℝ] H} (hK : Continuous K) (t : ℝ) :
    HasDerivAt (lieOdeFlow K) (K t * lieOdeFlow K t) t := by
  unfold lieOdeFlow
  exact TauCeti.hasDerivAt_dysonSeriesLeft hK t

/-- Uniqueness of solutions to `Q'(t) = K(t) Q(t)`: `Q(t) = lieOdeFlow K t * Q(0)`. -/
theorem eq_lieOdeFlow_mul [CompleteSpace H] {K : ℝ → H →L[ℝ] H} (hK : Continuous K)
    {Q : ℝ → H →L[ℝ] H} (hQ : ∀ t, HasDerivAt Q (K t * Q t) t) (t : ℝ) :
    Q t = lieOdeFlow K t * Q 0 := by
  unfold lieOdeFlow
  exact TauCeti.eq_dysonSeriesLeft_mul hK hQ t

/-- For a time-independent generator `K`, `lieOdeFlow (fun _ ↦ K) t = NormedSpace.exp (t • K)`. -/
theorem lieOdeFlow_const [CompleteSpace H] (K : H →L[ℝ] H) (t : ℝ) :
    lieOdeFlow (fun _ ↦ K) t = NormedSpace.exp (t • K) := by
  rw [lieOdeFlow_def, TauCeti.dysonSeriesLeft_const]

/-- When `K(t)` is continuous and pointwise skew-adjoint, `lieOdeFlow K t` lies in the unitary
group `unitary (H →L[ℝ] H)` for every `t : ℝ`. -/
theorem lieOdeFlow_mem_unitary [CompleteSpace H] {K : ℝ → H →L[ℝ] H} (hK : Continuous K)
    (hskew : ∀ t, IsSkewAdjoint (K t)) (t : ℝ) :
    lieOdeFlow K t ∈ unitary (H →L[ℝ] H) := by
  have hop : MulOpposite.op (lieOdeFlow K t) =
      TauCeti.dysonSeries (fun s ↦ MulOpposite.op (K s)) t := by
    rw [lieOdeFlow_def, TauCeti.op_dysonSeriesLeft]
  have hunit : TauCeti.dysonSeries (fun s ↦ MulOpposite.op (K s)) t ∈ unitary (H →L[ℝ] H)ᵐᵒᵖ := by
    refine TauCeti.dysonSeries_mem_unitary (MulOpposite.continuous_op.comp hK) (fun s ↦ ?_) t
    apply MulOpposite.unop_injective
    have hs := hskew s
    rw [isSkewAdjoint_def] at hs
    change ContinuousLinearMap.adjoint (K s) = -K s
    exact hs
  rw [Unitary.mem_iff] at hunit ⊢
  rcases hunit with ⟨h1, h2⟩
  have h1' : star (lieOdeFlow K t) * lieOdeFlow K t = 1 := by
    have := congrArg MulOpposite.unop h2
    simpa [← hop] using this
  have h2' : lieOdeFlow K t * star (lieOdeFlow K t) = 1 := by
    have := congrArg MulOpposite.unop h1
    simpa [← hop] using this
  exact ⟨h1', h2'⟩

/-- **Orthogonality conservation ODE identity (`neurips_sections/math_setup.tex`, Eq. 4)**:
$\frac{d}{dt}(Q(t)^\dagger Q(t)) = 0$ and $\dot{Q}(t)^\dagger Q(t) + Q(t)^\dagger \dot{Q}(t) = 0$
when `K` is continuous and pointwise skew-adjoint. -/
theorem hasDerivAt_adjoint_mul_lieOdeFlow [CompleteSpace H] {K : ℝ → H →L[ℝ] H}
    (hK : Continuous K) (hskew : ∀ t, IsSkewAdjoint (K t)) (t : ℝ) :
    ContinuousLinearMap.adjoint (K t * lieOdeFlow K t) * lieOdeFlow K t +
        ContinuousLinearMap.adjoint (lieOdeFlow K t) * (K t * lieOdeFlow K t) = 0 ∧
      HasDerivAt (fun s ↦ ContinuousLinearMap.adjoint (lieOdeFlow K s) * lieOdeFlow K s) 0 t := by
  refine ⟨?_, ?_⟩
  · have hk := hskew t
    rw [isSkewAdjoint_def] at hk
    change star (K t * lieOdeFlow K t) * lieOdeFlow K t +
      star (lieOdeFlow K t) * (K t * lieOdeFlow K t) = 0
    rw [star_mul]
    simp_rw [ContinuousLinearMap.star_eq_adjoint]
    rw [hk, mul_neg, neg_mul, ← mul_assoc, neg_add_cancel]
  · have hconst : (fun s ↦ ContinuousLinearMap.adjoint (lieOdeFlow K s) * lieOdeFlow K s) =
        fun _ ↦ (1 : H →L[ℝ] H) := by
      ext1 s
      simpa [ContinuousLinearMap.star_eq_adjoint] using
        (Unitary.mem_iff.mp (lieOdeFlow_mem_unitary hK hskew s)).1
    rw [hconst]
    exact hasDerivAt_const t (1 : H →L[ℝ] H)

/-- `lieOdeFlow K t` preserves inner products when `K` is continuous and skew-adjoint. -/
theorem inner_lieOdeFlow [CompleteSpace H] {K : ℝ → H →L[ℝ] H} (hK : Continuous K)
    (hskew : ∀ t, IsSkewAdjoint (K t)) (t : ℝ) (x y : H) :
    ⟪lieOdeFlow K t x, lieOdeFlow K t y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hu := Unitary.mem_iff.mp (lieOdeFlow_mem_unitary hK hskew t)
  calc
    ⟪lieOdeFlow K t x, lieOdeFlow K t y⟫_ℝ
      = ⟪(ContinuousLinearMap.adjoint (lieOdeFlow K t) * lieOdeFlow K t) x, y⟫_ℝ := by
          rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪(1 : H →L[ℝ] H) x, y⟫_ℝ := by
          rw [← ContinuousLinearMap.star_eq_adjoint, hu.1]
    _ = ⟪x, y⟫_ℝ := rfl

/-- `lieOdeFlow K t` preserves norms when `K` is continuous and skew-adjoint. -/
theorem norm_lieOdeFlow [CompleteSpace H] {K : ℝ → H →L[ℝ] H} (hK : Continuous K)
    (hskew : ∀ t, IsSkewAdjoint (K t)) (t : ℝ) (x : H) :
    ‖lieOdeFlow K t x‖ = ‖x‖ := by
  have h := inner_lieOdeFlow hK hskew t x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (lieOdeFlow K t x), norm_nonneg x]

end LieFlow

section OrthogonalGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (H) in
/-- **Definition 1 (`\mathcal{SO}(HS)`)**: the Hilbert–Schmidt orthogonal group, consisting of
operators `Q : H →L[ℝ] H` that can be written as `NormedSpace.exp K` (equivalently, solutions to
the autonomous skew-adjoint ODE `Q'(t) = K Q(t)`, `Q(0) = I`) for a skew-adjoint Hilbert–Schmidt
operator `K`. -/
def soHS : Set (H →L[ℝ] H) :=
  { Q : H →L[ℝ] H | ∃ K : H →L[ℝ] H, IsSkewAdjoint K ∧ K.IsHilbertSchmidt ∧ Q = NormedSpace.exp K }

/-- Definitional membership characterization of `soHS H`. -/
theorem mem_soHS_def (Q : H →L[ℝ] H) :
    (Q ∈ soHS H) =
      ∃ K : H →L[ℝ] H, IsSkewAdjoint K ∧ K.IsHilbertSchmidt ∧ Q = NormedSpace.exp K := by
  unfold soHS; rfl

/-- Membership characterization of `soHS H`. -/
@[simp, grind =]
theorem mem_soHS_iff {Q : H →L[ℝ] H} :
    Q ∈ soHS H ↔
      ∃ K : H →L[ℝ] H, IsSkewAdjoint K ∧ K.IsHilbertSchmidt ∧ Q = NormedSpace.exp K := by
  rw [mem_soHS_def]

/-- Characterization of `soHS H` via autonomous skew-adjoint Hilbert–Schmidt ODE flows
`lieOdeFlow (fun _ ↦ K) t` for `t > 0` (matching Definition 1 in `math_setup.tex`). -/
theorem mem_soHS_iff_exists_ode {Q : H →L[ℝ] H} :
    Q ∈ soHS H ↔
      ∃ (K : H →L[ℝ] H) (t : ℝ), 0 < t ∧ IsSkewAdjoint K ∧ K.IsHilbertSchmidt ∧
        Q = lieOdeFlow (fun _ ↦ K) t := by
  rw [mem_soHS_iff]
  constructor
  · rintro ⟨K, hskew, hhs, rfl⟩
    refine ⟨K, 1, zero_lt_one, hskew, hhs, ?_⟩
    rw [lieOdeFlow_const, one_smul]
  · rintro ⟨K, t, _, hskew, hhs, rfl⟩
    refine ⟨t • K, hskew.smul t, hhs.smul t, ?_⟩
    rw [lieOdeFlow_const]

/-- The identity operator belongs to `soHS H`. -/
theorem one_mem_soHS : (1 : H →L[ℝ] H) ∈ soHS H := by
  rw [mem_soHS_iff]
  exact ⟨0, isSkewAdjoint_zero, ContinuousLinearMap.isHilbertSchmidt_zero, by simp⟩

/-- Every element of `soHS H` is unitary (`Q† * Q = 1` and `Q * Q† = 1`). -/
theorem mem_unitary_of_mem_soHS {Q : H →L[ℝ] H} (hQ : Q ∈ soHS H) :
    Q ∈ unitary (H →L[ℝ] H) := by
  rw [mem_soHS_iff] at hQ
  rcases hQ with ⟨K, hskew, _, rfl⟩
  have h1 : NormedSpace.exp K = lieOdeFlow (fun _ ↦ K) 1 := by
    rw [lieOdeFlow_const, one_smul]
  rw [h1]
  exact lieOdeFlow_mem_unitary continuous_const (fun _ ↦ hskew) 1

/-- Every element of `soHS H` preserves inner products. -/
theorem inner_of_mem_soHS {Q : H →L[ℝ] H} (hQ : Q ∈ soHS H) (x y : H) :
    ⟪Q x, Q y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [mem_soHS_iff] at hQ
  rcases hQ with ⟨K, hskew, _, rfl⟩
  simpa [lieOdeFlow_const] using inner_lieOdeFlow continuous_const (fun _ ↦ hskew) 1 x y

/-- Every element of `soHS H` preserves norms. -/
theorem norm_of_mem_soHS {Q : H →L[ℝ] H} (hQ : Q ∈ soHS H) (x : H) :
    ‖Q x‖ = ‖x‖ := by
  rw [mem_soHS_iff] at hQ
  rcases hQ with ⟨K, hskew, _, rfl⟩
  simpa [lieOdeFlow_const] using norm_lieOdeFlow continuous_const (fun _ ↦ hskew) 1 x

/-- Every element of `soHS H` has operator norm `1` when `Nontrivial H`. -/
theorem opNorm_eq_one_of_mem_soHS [Nontrivial H] {Q : H →L[ℝ] H} (hQ : Q ∈ soHS H) :
    ‖Q‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, norm_of_mem_soHS hQ]
  · obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hle := ContinuousLinearMap.le_opNorm Q x
    rw [norm_of_mem_soHS hQ] at hle
    exact le_of_mul_le_mul_right (by simpa using hle) hnx

/-- `soHS H` is closed under adjoints (inverses). -/
theorem adjoint_mem_soHS {Q : H →L[ℝ] H} (hQ : Q ∈ soHS H) :
    ContinuousLinearMap.adjoint Q ∈ soHS H := by
  rw [mem_soHS_iff] at hQ ⊢
  rcases hQ with ⟨K, hskew, hhs, rfl⟩
  refine ⟨-K, hskew.neg, hhs.neg, ?_⟩
  rw [isSkewAdjoint_def] at hskew
  rw [← ContinuousLinearMap.star_eq_adjoint, NormedSpace.star_exp,
    ContinuousLinearMap.star_eq_adjoint, hskew]

variable (H) in
/-- **Definition 2 (`\mathcal{SO}(\mathrm{fin})`)**: the subset of `soHS H` consisting of
finite-like orthogonal operators that act as the identity on the orthogonal complement `Vᗮ` of
some finite-dimensional subspace `V : Submodule ℝ H`. -/
def soFin : Set (H →L[ℝ] H) :=
  { Q : H →L[ℝ] H | Q ∈ soHS H ∧ ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ ∀ v ∈ Vᗮ, Q v = v }

/-- Definitional membership characterization of `soFin H`. -/
theorem mem_soFin_def (Q : H →L[ℝ] H) :
    (Q ∈ soFin H) =
      (Q ∈ soHS H ∧ ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ ∀ v ∈ Vᗮ, Q v = v) := by
  unfold soFin; rfl

/-- Membership characterization of `soFin H`. -/
@[simp, grind =]
theorem mem_soFin_iff {Q : H →L[ℝ] H} :
    Q ∈ soFin H ↔
      Q ∈ soHS H ∧ ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ ∀ v ∈ Vᗮ, Q v = v := by
  rw [mem_soFin_def]

/-- `soFin H` is a subset of `soHS H`. -/
theorem soFin_subset_soHS : soFin H ⊆ soHS H :=
  fun _ hQ ↦ hQ.1

/-- The identity operator belongs to `soFin H`. -/
theorem one_mem_soFin : (1 : H →L[ℝ] H) ∈ soFin H := by
  rw [mem_soFin_iff]
  exact ⟨one_mem_soHS, ⊥, inferInstance, fun _ _ ↦ rfl⟩

end OrthogonalGroup

section ReachableSet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (H) in
/-- **Reachable set $\mathcal{Q}_T$ (`neurips_sections/theory1.tex`)**: the set of operators
`Q(T) = lieOdeFlow K T` obtained at time `T > 0` by integrating a continuous time-dependent
rank-2 skew-adjoint generator `K(t) = α(t) ⊗ β(t) - β(t) ⊗ α(t)` with `α, β : ℝ → H`
continuous. -/
def rankTwoReachableSet (T : ℝ) : Set (H →L[ℝ] H) :=
  { Q : H →L[ℝ] H | ∃ α β : ℝ → H, Continuous α ∧ Continuous β ∧
      Q = lieOdeFlow (fun t ↦ rankTwoSkewOp (α t) (β t)) T }

/-- Definitional membership characterization of `rankTwoReachableSet H T`. -/
theorem mem_rankTwoReachableSet_def (T : ℝ) (Q : H →L[ℝ] H) :
    (Q ∈ rankTwoReachableSet H T) =
      ∃ α β : ℝ → H, Continuous α ∧ Continuous β ∧
        Q = lieOdeFlow (fun t ↦ rankTwoSkewOp (α t) (β t)) T := by
  unfold rankTwoReachableSet; rfl

/-- Membership characterization of `rankTwoReachableSet H T`. -/
@[simp, grind =]
theorem mem_rankTwoReachableSet_iff {T : ℝ} {Q : H →L[ℝ] H} :
    Q ∈ rankTwoReachableSet H T ↔
      ∃ α β : ℝ → H, Continuous α ∧ Continuous β ∧
        Q = lieOdeFlow (fun t ↦ rankTwoSkewOp (α t) (β t)) T := by
  rw [mem_rankTwoReachableSet_def]

end ReachableSet

/-! ### Variational objective for operator diagonalization -/

section VariationalObjective

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Variational diagonalization objective (`neurips_sections/theory2.tex`, Eq. 7)**:
$$\mathcal{J}(Q) = \sum_{i=0}^{\infty} p(i)\,\langle Q \varphi_i, A Q \varphi_i \rangle.$$ -/
noncomputable def variationalDiagObjective (p : ℕ → ℝ) (A : H →L[ℝ] H)
    (φ : HilbertBasis ℕ ℝ H) (Q : H →L[ℝ] H) : ℝ :=
  ∑' i : ℕ, p i * ⟪Q (φ i), A (Q (φ i))⟫_ℝ

/-- Definitional expansion of `variationalDiagObjective`. -/
theorem variationalDiagObjective_def (p : ℕ → ℝ) (A : H →L[ℝ] H)
    (φ : HilbertBasis ℕ ℝ H) (Q : H →L[ℝ] H) :
    variationalDiagObjective p A φ Q = ∑' i : ℕ, p i * ⟪Q (φ i), A (Q (φ i))⟫_ℝ := by
  unfold variationalDiagObjective; rfl

end VariationalObjective

end Papers.arxiv_2605_19959
