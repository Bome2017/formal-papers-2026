module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Sæbye Carøe, Mirza
   Karamehmedović, Pierre Maréchal, "Interpolating between Tikhonov regularization and
   spectral cutoff", arXiv:2602.09505 (v1), https://arxiv.org/abs/2602.09505v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Pseudoinverse, Ill-Posedness, Regularization, and Singular Value Expansions

Operator-theoretic foundations under standard Lean axioms for linear ill-posed inverse problems
between `RCLike` Hilbert spaces `F` and `G`, covering bounded and maximal unbounded multiplication
operators on `L²(M, μ; 𝕜)`, the reduced and injective minimum modulus, the densely defined
unbounded Moore–Penrose pseudoinverse `T†`, equivalences of ill-posedness, regularization schemes
with parameter choice rules (including the Engl–Hanke–Neubauer pointwise convergence criterion),
and the singular value expansion `T = W [σ] V*` together with its adjoint, normal, pseudoinverse,
and closed-range characterizations.

## Main declarations

* `Papers.arxiv_2602_09505.l2BoundedMult`, `Papers.arxiv_2602_09505.l2UnboundedMultDomain`,
  `Papers.arxiv_2602_09505.l2UnboundedMult`: bounded `L^∞` multiplication operators and maximal
  unbounded multiplication operators on `Lp 𝕜 2 μ`, with pointwise a.e., algebraic, norm, adjoint,
  self-adjointness, and `L²` norm-square integral identities.
* `Papers.arxiv_2602_09505.reducedMinModulus`, `Papers.arxiv_2602_09505.minModulus`,
  `Papers.arxiv_2602_09505.reducedMinModulus_eq_minModulus`: reduced minimum modulus on
  `(\mathrm{ker}\,T)ᗮ` and injective specialization.
* `Papers.arxiv_2602_09505.unboundedMoorePenroseDomain`,
  `Papers.arxiv_2602_09505.unboundedMoorePenrose`,
  `Papers.arxiv_2602_09505.unboundedMoorePenrose_apply_eq_iff`: densely defined unbounded
  Moore–Penrose pseudoinverse `T†` on `\mathrm{ran}\,T + (\mathrm{ran}\,T)ᗮ` and its minimum-norm
  least-squares characterization.
* `Papers.arxiv_2602_09505.minModulus_eq_zero_iff_not_antilipschitz`,
  `Papers.arxiv_2602_09505.minModulus_eq_zero_iff_not_isClosed_range`,
  `Papers.arxiv_2602_09505.not_isClosed_range_iff_unbounded_moorePenrose`: equivalences between
  vanishing minimum modulus, non-closed range, and unboundedness of `T†`.
* `Papers.arxiv_2602_09505.IsRegularization`,
  `Papers.arxiv_2602_09505.isRegularization_iff_uniform`,
  `Papers.arxiv_2602_09505.isRegularization_of_tendsto_unboundedMoorePenrose`: regularization
  families via parameter choice rules and sufficient condition from pointwise convergence on
  `D(T†)`.
* `Papers.arxiv_2602_09505.SingularValueExpansion`,
  `Papers.arxiv_2602_09505.SingularValueExpansion.adjoint_eq`,
  `Papers.arxiv_2602_09505.SingularValueExpansion.adjoint_comp_self_eq`,
  `Papers.arxiv_2602_09505.SingularValueExpansion.mem_unboundedMoorePenroseDomain_iff`,
  `Papers.arxiv_2602_09505.SingularValueExpansion.unboundedMoorePenrose_apply`,
  `Papers.arxiv_2602_09505.SingularValueExpansion.not_isClosed_range_iff_not_ae_bddBelow`:
  singular value expansion `T = W [σ] V*`, structural factorizations for `T*`, `T* T`, and
  `T† = V [σ⁻¹] W*`, and the Crane–Gockenbach closed-range criterion.

## Source correspondence

Corresponds to `arXiv:2602.09505v1` (`main.tex`, lines 280–406):
* Section 1: `reducedMinModulus`, `minModulus`,
  `reducedMinModulus_eq_minModulus`, `unboundedMoorePenroseDomain`, `unboundedMoorePenrose`,
  `minModulus_eq_zero_iff_not_isClosed_range`, `not_isClosed_range_iff_unbounded_moorePenrose`.
* Section 2.1 (`\label{sve}`, SVE diagram and factorizations, Crane–Gockenbach criterion, and
  regularization of `T†`): `SingularValueExpansion` and its structural theorems, `IsRegularization`,
  `isRegularization_of_tendsto_unboundedMoorePenrose`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2602_09505

/-! ### Part 1: Bounded and unbounded multiplication operators on `Lp 𝕜 2 μ` -/

section MultiplicationOperators

variable {𝕜 M : Type*} [RCLike 𝕜] [MeasurableSpace M]

/-- Embedding a real `L^p` function into `𝕜` preserves `MemLp`. -/
theorem memLp_ofReal {μ : Measure M} {p : ℝ≥0∞} {σ : M → ℝ} (hσ : MemLp σ p μ) :
    MemLp (fun x ↦ (σ x : 𝕜)) p μ := by
  rw [memLp_iff]
  have hm : AEStronglyMeasurable (fun x ↦ (σ x : 𝕜)) μ :=
    RCLike.continuous_ofReal.comp_aestronglyMeasurable hσ.aestronglyMeasurable
  rw [eLpNorm_congr_norm_ae hm hσ.aestronglyMeasurable (Eventually.of_forall fun x ↦ by simp)]
  exact hσ.eLpNorm_lt_top

/-- Pointwise conjugation of a `𝕜`-valued `L^p` function preserves `MemLp`. -/
theorem memLp_star {μ : Measure M} {p : ℝ≥0∞} {φ : M → 𝕜} (hφ : MemLp φ p μ) :
    MemLp (star ∘ φ) p μ := by
  rw [memLp_iff]
  have hm : AEStronglyMeasurable (star ∘ φ) μ :=
    continuous_star.comp_aestronglyMeasurable hφ.aestronglyMeasurable
  rw [eLpNorm_congr_norm_ae hm hφ.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ norm_star (φ x))]
  exact hφ.eLpNorm_lt_top

/-- Bounded multiplication operator `[φ]` on `Lp 𝕜 2 μ` associated with an essentially bounded
symbol `φ : M → 𝕜`. -/
def l2BoundedMult (μ : Measure M) (φ : M → 𝕜) (hφ : MemLp φ ∞ μ) :
    Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  (ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] 𝕜 →L[𝕜] 𝕜).holderL μ ∞ 2 2 (hφ.toLp φ)

/-- Definitional formula for `l2BoundedMult` via Hölder scalar multiplication on `Lp`. -/
theorem l2BoundedMult_def (μ : Measure M) (φ : M → 𝕜) (hφ : MemLp φ ∞ μ) :
    l2BoundedMult μ φ hφ =
      (ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] 𝕜 →L[𝕜] 𝕜).holderL μ ∞ 2 2 (hφ.toLp φ) :=
  rfl

/-- `l2BoundedMult μ φ hφ` acts by pointwise multiplication `μ`-almost everywhere. -/
theorem l2BoundedMult_apply_ae (μ : Measure M) (φ : M → 𝕜) (hφ : MemLp φ ∞ μ)
    (f : Lp 𝕜 2 μ) :
    ∀ᵐ x ∂μ, l2BoundedMult μ φ hφ f x = φ x * f x := by
  have h1 : l2BoundedMult μ φ hφ f =ᵐ[μ] fun x ↦ (hφ.toLp φ) x • f x := by
    simpa only [l2BoundedMult, ContinuousLinearMap.holderL_apply_apply,
      ContinuousLinearMap.lsmul_apply] using
      (ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] 𝕜 →L[𝕜] 𝕜).coeFn_holder (r := 2) (hφ.toLp φ) f
  filter_upwards [h1, hφ.coeFn_toLp] with x hx hφx
  rw [hx, hφx, smul_eq_mul]

/-- Characterization of `l2BoundedMult μ φ hφ f = g` by pointwise equality `μ`-almost everywhere. -/
theorem l2BoundedMult_apply_eq_iff (μ : Measure M) (φ : M → 𝕜) (hφ : MemLp φ ∞ μ)
    (f g : Lp 𝕜 2 μ) :
    l2BoundedMult μ φ hφ f = g ↔ ∀ᵐ x ∂μ, φ x * f x = g x := by
  refine ⟨?_, fun h ↦ Lp.ext ?_⟩
  · rintro rfl
    filter_upwards [l2BoundedMult_apply_ae μ φ hφ f] with x hx using hx.symm
  · filter_upwards [l2BoundedMult_apply_ae μ φ hφ f, h] with x hx₁ hx₂
    exact hx₁.trans hx₂

/-- Symbols agreeing `μ`-almost everywhere induce the same bounded multiplication operator. -/
theorem l2BoundedMult_congr_ae (μ : Measure M) {φ₁ φ₂ : M → 𝕜}
    (h₁ : MemLp φ₁ ∞ μ) (h₂ : MemLp φ₂ ∞ μ) (h : φ₁ =ᵐ[μ] φ₂) :
    l2BoundedMult μ φ₁ h₁ = l2BoundedMult μ φ₂ h₂ := by
  ext1 f
  rw [l2BoundedMult_apply_eq_iff]
  filter_upwards [l2BoundedMult_apply_ae μ φ₂ h₂ f, h] with x hx₂ hx
  rw [hx₂, hx]

/-- A bounded operator on `Lp 𝕜 2 μ` equals `l2BoundedMult μ φ hφ` if and only if it acts
pointwise as multiplication by `φ` almost everywhere on every `f ∈ Lp 𝕜 2 μ`. -/
theorem eq_l2BoundedMult_iff (μ : Measure M) (φ : M → 𝕜) (hφ : MemLp φ ∞ μ)
    (A : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) :
    A = l2BoundedMult μ φ hφ ↔ ∀ f : Lp 𝕜 2 μ, ∀ᵐ x ∂μ, A f x = φ x * f x := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl f
    exact l2BoundedMult_apply_ae μ φ hφ f
  · ext1 f
    apply Lp.ext
    filter_upwards [h f, l2BoundedMult_apply_ae μ φ hφ f] with x hx₁ hx₂
    exact hx₁.trans hx₂.symm

@[simp, grind =]
theorem l2BoundedMult_one (μ : Measure M) (h1 : MemLp (1 : M → 𝕜) ∞ μ) :
    l2BoundedMult μ 1 h1 = ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ) := by
  symm
  rw [eq_l2BoundedMult_iff]
  exact fun f ↦ Eventually.of_forall fun x ↦ by simp

@[simp, grind =]
theorem l2BoundedMult_zero (μ : Measure M) (h0 : MemLp (0 : M → 𝕜) ∞ μ) :
    l2BoundedMult μ 0 h0 = 0 := by
  symm
  rw [eq_l2BoundedMult_iff]
  intro f
  filter_upwards [Lp.coeFn_zero 𝕜 2 μ] with x hx
  have hx' : (0 : Lp 𝕜 2 μ) x = 0 := hx
  rw [zero_apply, hx', Pi.zero_apply, zero_mul]

/-- Pointwise addition of essentially bounded symbols corresponds to operator addition. -/
theorem l2BoundedMult_add (μ : Measure M) {φ₁ φ₂ : M → 𝕜}
    (h₁ : MemLp φ₁ ∞ μ) (h₂ : MemLp φ₂ ∞ μ) (h₁₂ : MemLp (φ₁ + φ₂) ∞ μ) :
    l2BoundedMult μ (φ₁ + φ₂) h₁₂ = l2BoundedMult μ φ₁ h₁ + l2BoundedMult μ φ₂ h₂ := by
  symm
  rw [eq_l2BoundedMult_iff]
  intro f
  filter_upwards [Lp.coeFn_add (l2BoundedMult μ φ₁ h₁ f) (l2BoundedMult μ φ₂ h₂ f),
    l2BoundedMult_apply_ae μ φ₁ h₁ f, l2BoundedMult_apply_ae μ φ₂ h₂ f] with x hadd hx₁ hx₂
  rw [add_apply, hadd, Pi.add_apply, Pi.add_apply, hx₁, hx₂, add_mul]

/-- Pointwise subtraction of essentially bounded symbols corresponds to operator subtraction. -/
theorem l2BoundedMult_sub (μ : Measure M) {φ₁ φ₂ : M → 𝕜}
    (h₁ : MemLp φ₁ ∞ μ) (h₂ : MemLp φ₂ ∞ μ) (h₁₂ : MemLp (φ₁ - φ₂) ∞ μ) :
    l2BoundedMult μ (φ₁ - φ₂) h₁₂ = l2BoundedMult μ φ₁ h₁ - l2BoundedMult μ φ₂ h₂ := by
  symm
  rw [eq_l2BoundedMult_iff]
  intro f
  filter_upwards [Lp.coeFn_sub (l2BoundedMult μ φ₁ h₁ f) (l2BoundedMult μ φ₂ h₂ f),
    l2BoundedMult_apply_ae μ φ₁ h₁ f, l2BoundedMult_apply_ae μ φ₂ h₂ f] with x hsub hx₁ hx₂
  rw [sub_apply, hsub, Pi.sub_apply, Pi.sub_apply, hx₁, hx₂, sub_mul]

/-- Scalar multiplication of an essentially bounded symbol corresponds to operator scaling. -/
theorem l2BoundedMult_smul (μ : Measure M) (c : 𝕜) {φ : M → 𝕜}
    (hφ : MemLp φ ∞ μ) (hcφ : MemLp (c • φ) ∞ μ) :
    l2BoundedMult μ (c • φ) hcφ = c • l2BoundedMult μ φ hφ := by
  symm
  rw [eq_l2BoundedMult_iff]
  intro f
  filter_upwards [Lp.coeFn_smul c (l2BoundedMult μ φ hφ f),
    l2BoundedMult_apply_ae μ φ hφ f] with x hsmul hx
  rw [smul_apply, hsmul, Pi.smul_apply, Pi.smul_apply, hx, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Composition of bounded multiplication operators multiplies their symbols. -/
theorem l2BoundedMult_comp (μ : Measure M) {φ₁ φ₂ : M → 𝕜}
    (h₁ : MemLp φ₁ ∞ μ) (h₂ : MemLp φ₂ ∞ μ) (h₁₂ : MemLp (φ₁ * φ₂) ∞ μ) :
    l2BoundedMult μ φ₁ h₁ ∘L l2BoundedMult μ φ₂ h₂ = l2BoundedMult μ (φ₁ * φ₂) h₁₂ := by
  rw [eq_l2BoundedMult_iff]
  intro f
  filter_upwards [l2BoundedMult_apply_ae μ φ₁ h₁ (l2BoundedMult μ φ₂ h₂ f),
    l2BoundedMult_apply_ae μ φ₂ h₂ f] with x hx₁ hx₂
  simp [ContinuousLinearMap.comp_apply, hx₁, hx₂, mul_assoc]

/-- Almost-everywhere bound `‖φ x‖ ≤ C` yields the `L²` norm estimate
`‖l2BoundedMult μ φ hφ f‖ ≤ C * ‖f‖`. -/
theorem norm_l2BoundedMult_apply_le_of_ae_bound (μ : Measure M) {φ : M → 𝕜}
    (hφ : MemLp φ ∞ μ) {C : ℝ} (hbound : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) (f : Lp 𝕜 2 μ) :
    ‖l2BoundedMult μ φ hφ f‖ ≤ C * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [l2BoundedMult_apply_ae μ φ hφ f, hbound] with x hx hCx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right hCx (norm_nonneg (f x))

/-- Almost-everywhere bound `‖φ x‖ ≤ C` with `0 ≤ C` bounds the operator norm of
`l2BoundedMult μ φ hφ` by `C`. -/
theorem norm_l2BoundedMult_le_of_ae_bound (μ : Measure M) {φ : M → 𝕜}
    (hφ : MemLp φ ∞ μ) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) :
    ‖l2BoundedMult μ φ hφ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (norm_l2BoundedMult_apply_le_of_ae_bound μ hφ hbound)

/-- The Hilbert-space adjoint of `l2BoundedMult μ φ hφ` is multiplication by `star ∘ φ`. -/
theorem l2BoundedMult_adjoint (μ : Measure M) (φ : M → 𝕜) (hφ : MemLp φ ∞ μ)
    (hφ_star : MemLp (star ∘ φ) ∞ μ) :
    (l2BoundedMult μ φ hφ).adjoint = l2BoundedMult μ (star ∘ φ) hφ_star := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [l2BoundedMult_apply_ae μ (star ∘ φ) hφ_star f,
    l2BoundedMult_apply_ae μ φ hφ g] with x hf hg
  rw [hf, hg, Function.comp_apply, ← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right,
    RCLike.star_def, RCLike.conj_conj]

/-- Bounded multiplication by a real-valued symbol `x ↦ (σ x : 𝕜)` equals its own adjoint. -/
@[simp, grind =]
theorem l2BoundedMult_ofReal_adjoint (μ : Measure M) (σ : M → ℝ)
    (hσ : MemLp (fun x ↦ (σ x : 𝕜)) ∞ μ) :
    (l2BoundedMult μ (fun x ↦ (σ x : 𝕜)) hσ).adjoint =
      l2BoundedMult μ (fun x ↦ (σ x : 𝕜)) hσ := by
  rw [l2BoundedMult_adjoint μ (fun x ↦ (σ x : 𝕜)) hσ (memLp_star hσ)]
  exact l2BoundedMult_congr_ae μ _ _ (Eventually.of_forall fun x ↦ by simp)

/-- Bounded multiplication by a real-valued symbol `x ↦ (σ x : 𝕜)` is self-adjoint on
`Lp 𝕜 2 μ`. -/
theorem isSelfAdjoint_l2BoundedMult_ofReal (μ : Measure M) (σ : M → ℝ)
    (hσ : MemLp (fun x ↦ (σ x : 𝕜)) ∞ μ) :
    _root_.IsSelfAdjoint (l2BoundedMult μ (fun x ↦ (σ x : 𝕜)) hσ) := by
  rw [_root_.IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, l2BoundedMult_ofReal_adjoint]

/-- Squared `L²` norm of `l2BoundedMult μ φ hφ f` as the integral of `‖φ x‖² ‖f x‖²`. -/
theorem norm_sq_l2BoundedMult_apply (μ : Measure M) (φ : M → 𝕜) (hφ : MemLp φ ∞ μ)
    (f : Lp 𝕜 2 μ) :
    ‖l2BoundedMult μ φ hφ f‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 * ‖f x‖ ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [l2BoundedMult_apply_ae μ φ hφ f] with x hx
  rw [hx, norm_mul, mul_pow]

/-- Maximal `L²` domain `{f ∈ Lp 𝕜 2 μ | φ · f ∈ L²(μ)}` of an unbounded multiplication operator
with symbol `φ : M → 𝕜`. -/
def l2UnboundedMultDomain (μ : Measure M) (φ : M → 𝕜) : Submodule 𝕜 (Lp 𝕜 2 μ) where
  carrier := {f : Lp 𝕜 2 μ | MemLp (fun x ↦ φ x * f x) 2 μ}
  add_mem' {f g} hf hg :=
    (hf.add hg).ae_eq <| by
      filter_upwards [Lp.coeFn_add f g] with x hx
      rw [Pi.add_apply, hx, Pi.add_apply, mul_add]
  zero_mem' :=
    MemLp.zero.ae_eq <| by
      filter_upwards [Lp.coeFn_zero 𝕜 2 μ] with x hx
      rw [Pi.zero_apply, hx, Pi.zero_apply, mul_zero]
  smul_mem' c {f} hf :=
    (hf.const_smul c).ae_eq <| by
      filter_upwards [Lp.coeFn_smul c f] with x hx
      rw [Pi.smul_apply, hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

@[simp, grind =]
theorem mem_l2UnboundedMultDomain_iff (μ : Measure M) (φ : M → 𝕜) (f : Lp 𝕜 2 μ) :
    f ∈ l2UnboundedMultDomain μ φ ↔ MemLp (fun x ↦ φ x * f x) 2 μ :=
  Iff.rfl

/-- For an `AEMeasurable` symbol `φ`, membership in `l2UnboundedMultDomain μ φ` is equivalent to
integrability of `x ↦ ‖φ x‖² * ‖f x‖²`. -/
theorem mem_l2UnboundedMultDomain_iff_integrable (μ : Measure M) {φ : M → 𝕜}
    (hφ : AEMeasurable φ μ) (f : Lp 𝕜 2 μ) :
    f ∈ l2UnboundedMultDomain μ φ ↔ Integrable (fun x ↦ ‖φ x‖ ^ 2 * ‖f x‖ ^ 2) μ := by
  have hm : AEStronglyMeasurable (fun x ↦ φ x * f x) μ :=
    hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  rw [mem_l2UnboundedMultDomain_iff, memLp_two_iff_integrable_sq_norm hm]
  exact integrable_congr (Eventually.of_forall fun x ↦ by dsimp only; rw [norm_mul, mul_pow])

/-- Maximal unbounded multiplication operator `[φ]` on `Lp 𝕜 2 μ` associated with an
`AEMeasurable` symbol `φ : M → 𝕜`. -/
def l2UnboundedMult (μ : Measure M) (φ : M → 𝕜) (hφ : AEMeasurable φ μ) :
    Lp 𝕜 2 μ →ₗ.[𝕜] Lp 𝕜 2 μ where
  domain := l2UnboundedMultDomain μ φ
  toFun :=
    let mkLp (f : l2UnboundedMultDomain μ φ) : Lp 𝕜 2 μ :=
      ⟨AEEqFun.mk (fun x ↦ φ x * (f : Lp 𝕜 2 μ) x)
        (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (f : Lp 𝕜 2 μ))),
        by
          rw [Lp.mem_Lp_iff_eLpNorm_lt_top, eLpNorm_aeeqFun]
          exact (mem_l2UnboundedMultDomain_iff μ φ (f : Lp 𝕜 2 μ)).mp f.2⟩
    { toFun := mkLp
      map_add' := fun f g ↦ by
        apply Lp.ext
        have hcoe : ∀ u : l2UnboundedMultDomain μ φ,
            ∀ᵐ x ∂μ, mkLp u x = φ x * (u : Lp 𝕜 2 μ) x := fun u ↦ AEEqFun.coeFn_mk _ _
        filter_upwards [hcoe (f + g), Lp.coeFn_add (mkLp f) (mkLp g), hcoe f, hcoe g,
          Lp.coeFn_add (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 μ)] with x hfg hadd hf hg hsum
        rw [hfg, hadd, Submodule.coe_add, hsum, Pi.add_apply, Pi.add_apply, hf, hg, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply]
        apply Lp.ext
        have hcoe : ∀ u : l2UnboundedMultDomain μ φ,
            ∀ᵐ x ∂μ, mkLp u x = φ x * (u : Lp 𝕜 2 μ) x := fun u ↦ AEEqFun.coeFn_mk _ _
        filter_upwards [hcoe (c • f), Lp.coeFn_smul c (mkLp f), hcoe f,
          Lp.coeFn_smul c (f : Lp 𝕜 2 μ)] with x hcf hsmul hf hcs
        rw [hcf, hsmul, Submodule.coe_smul, hcs, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, hf, mul_left_comm] }

@[simp, grind =]
theorem l2UnboundedMult_domain (μ : Measure M) (φ : M → 𝕜) (hφ : AEMeasurable φ μ) :
    (l2UnboundedMult μ φ hφ).domain = l2UnboundedMultDomain μ φ :=
  rfl

/-- `l2UnboundedMult μ φ hφ` acts by pointwise multiplication `μ`-almost everywhere on its
domain. -/
theorem l2UnboundedMult_apply_ae (μ : Measure M) (φ : M → 𝕜) (hφ : AEMeasurable φ μ)
    (f : (l2UnboundedMult μ φ hφ).domain) :
    ∀ᵐ x ∂μ, l2UnboundedMult μ φ hφ f x = φ x * (f : Lp 𝕜 2 μ) x :=
  AEEqFun.coeFn_mk _ _

/-- Characterization of `l2UnboundedMult μ φ hφ f = g` by pointwise equality `μ`-almost
everywhere. -/
theorem l2UnboundedMult_apply_eq_iff (μ : Measure M) (φ : M → 𝕜) (hφ : AEMeasurable φ μ)
    (f : (l2UnboundedMult μ φ hφ).domain) (g : Lp 𝕜 2 μ) :
    l2UnboundedMult μ φ hφ f = g ↔ ∀ᵐ x ∂μ, φ x * (f : Lp 𝕜 2 μ) x = g x := by
  refine ⟨?_, fun h ↦ Lp.ext ?_⟩
  · rintro rfl
    filter_upwards [l2UnboundedMult_apply_ae μ φ hφ f] with x hx using hx.symm
  · filter_upwards [l2UnboundedMult_apply_ae μ φ hφ f, h] with x hx₁ hx₂
    exact hx₁.trans hx₂

/-- Squared `L²` norm of `l2UnboundedMult μ φ hφ f` as the integral of `‖φ x‖² ‖f x‖²`. -/
theorem norm_sq_l2UnboundedMult_apply (μ : Measure M) (φ : M → 𝕜) (hφ : AEMeasurable φ μ)
    (f : (l2UnboundedMult μ φ hφ).domain) :
    ‖l2UnboundedMult μ φ hφ f‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 * ‖(f : Lp 𝕜 2 μ) x‖ ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [l2UnboundedMult_apply_ae μ φ hφ f] with x hx
  rw [hx, norm_mul, mul_pow]

end MultiplicationOperators

/-! ### Part 2: Minimum modulus, unbounded Moore–Penrose pseudoinverse, and ill-posedness -/

/-- On a nontrivial `𝕜`-inner product space `F`, the unit sphere `{f : F | ‖f‖ = 1}` is
nonempty. -/
theorem unitSphere_nonempty (𝕜 : Type*) [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [Nontrivial F] : ({f : F | ‖f‖ = 1} : Set F).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  refine ⟨((‖v‖ : 𝕜))⁻¹ • v, ?_⟩
  simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

section MinModulus

variable {𝕜 F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- The reduced minimum modulus `\inf \{ ‖T f‖ \mid f ∈ (\mathrm{ker}\,T)ᗮ, ‖f‖ = 1 \}` of a
bounded linear operator `T : F →L[𝕜] G`. -/
def reducedMinModulus (T : F →L[𝕜] G) : ℝ :=
  sInf ((fun f : F ↦ ‖T f‖) '' {f : F | f ∈ T.kerᗮ ∧ ‖f‖ = 1})

/-- Definitional formula for `reducedMinModulus`. -/
theorem reducedMinModulus_def (T : F →L[𝕜] G) :
    reducedMinModulus T = sInf ((fun f : F ↦ ‖T f‖) '' {f : F | f ∈ T.kerᗮ ∧ ‖f‖ = 1}) :=
  rfl

/-- The minimum modulus `\inf \{ ‖T f‖ \mid ‖f‖ = 1 \}` of a bounded linear operator
`T : F →L[𝕜] G`. -/
def minModulus (T : F →L[𝕜] G) : ℝ :=
  sInf ((fun f : F ↦ ‖T f‖) '' {f : F | ‖f‖ = 1})

/-- Definitional formula for `minModulus`. -/
theorem minModulus_def (T : F →L[𝕜] G) :
    minModulus T = sInf ((fun f : F ↦ ‖T f‖) '' {f : F | ‖f‖ = 1}) :=
  rfl

/-- The reduced minimum modulus of `T` is nonnegative. -/
theorem reducedMinModulus_nonneg (T : F →L[𝕜] G) : 0 ≤ reducedMinModulus T := by
  rw [reducedMinModulus]; refine Real.sInf_nonneg ?_; rintro _ ⟨f, _, rfl⟩; exact norm_nonneg (T f)

/-- The minimum modulus of `T` is nonnegative. -/
theorem minModulus_nonneg (T : F →L[𝕜] G) : 0 ≤ minModulus T := by
  rw [minModulus]; refine Real.sInf_nonneg ?_; rintro _ ⟨f, _, rfl⟩; exact norm_nonneg (T f)

/-- The image of `{f : F | ‖f‖ = 1}` under `f ↦ ‖T f‖` is bounded below by `0`. -/
theorem bddBelow_image_norm_unitSphere (T : F →L[𝕜] G) :
    BddBelow ((fun f : F ↦ ‖T f‖) '' {f : F | ‖f‖ = 1}) :=
  ⟨0, by rintro _ ⟨f, _, rfl⟩; exact norm_nonneg (T f)⟩

/-- The image of `{f : F | f ∈ (ker T)ᗮ ∧ ‖f‖ = 1}` under `f ↦ ‖T f‖` is bounded below by `0`. -/
theorem bddBelow_image_norm_kerOrthogonal_unitSphere (T : F →L[𝕜] G) :
    BddBelow ((fun f : F ↦ ‖T f‖) '' {f : F | f ∈ T.kerᗮ ∧ ‖f‖ = 1}) :=
  ⟨0, by rintro _ ⟨f, _, rfl⟩; exact norm_nonneg (T f)⟩

/-- For any unit vector `f`, `minModulus T ≤ ‖T f‖`. -/
theorem minModulus_le_norm_of_norm_eq_one (T : F →L[𝕜] G) {f : F} (hf : ‖f‖ = 1) :
    minModulus T ≤ ‖T f‖ :=
  csInf_le (bddBelow_image_norm_unitSphere T) ⟨f, hf, rfl⟩

/-- Homogeneous lower bound `minModulus T * ‖f‖ ≤ ‖T f‖` for every `f : F`. -/
theorem minModulus_mul_norm_le (T : F →L[𝕜] G) (f : F) :
    minModulus T * ‖f‖ ≤ ‖T f‖ := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    let u : F := ((‖f‖ : 𝕜))⁻¹ • f
    have hle := minModulus_le_norm_of_norm_eq_one T (f := u)
      (by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne'])
    rw [show ‖T u‖ = ‖f‖⁻¹ * ‖T f‖ by simp [u, map_smul, norm_smul]] at hle
    exact (le_inv_mul_iff₀' hpos).mp hle

/-- On a nontrivial domain `F`, a real constant `c` bounds `minModulus T` from below if and only if
`c * ‖f‖ ≤ ‖T f‖` for all `f : F`. -/
theorem le_minModulus_iff [Nontrivial F] (T : F →L[𝕜] G) {c : ℝ} :
    c ≤ minModulus T ↔ ∀ f : F, c * ‖f‖ ≤ ‖T f‖ := by
  refine ⟨fun hc f ↦ (mul_le_mul_of_nonneg_right hc (norm_nonneg f)).trans
    (minModulus_mul_norm_le T f), fun h ↦ le_csInf ((unitSphere_nonempty 𝕜).image _) ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  simpa only [Set.mem_ofPred_eq.mp hf, mul_one] using h f

/-- When `T` is injective, the reduced minimum modulus coincides with the minimum modulus. -/
theorem reducedMinModulus_eq_minModulus (T : F →L[𝕜] G) (hT : Function.Injective T) :
    reducedMinModulus T = minModulus T := by
  have horth : T.kerᗮ = ⊤ := by rw [LinearMap.ker_eq_bot.mpr hT, Submodule.bot_orthogonal_eq_top]
  simp [reducedMinModulus, minModulus, horth]

/-- On a nontrivial domain `F`, `minModulus T = 0` if and only if `T` is not bounded below by any
positive constant. -/
theorem minModulus_eq_zero_iff_not_antilipschitz [Nontrivial F] (T : F →L[𝕜] G) :
    minModulus T = 0 ↔ ¬ ∃ c > 0, ∀ f : F, c * ‖f‖ ≤ ‖T f‖ := by
  refine ⟨fun h0 ⟨c, hc, hbound⟩ ↦ by linarith [(le_minModulus_iff T).mpr hbound], fun hnot ↦ ?_⟩
  by_contra hne
  exact hnot ⟨minModulus T, lt_of_le_of_ne (minModulus_nonneg T) (Ne.symm hne),
    minModulus_mul_norm_le T⟩

end MinModulus

section UnboundedMoorePenrose

variable {𝕜 F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- The maximal domain `\mathrm{ran}\,T + (\mathrm{ran}\,T)ᗮ` of the unbounded Moore–Penrose
pseudoinverse `T†` of a bounded linear operator `T : F →L[𝕜] G`. -/
def unboundedMoorePenroseDomain (T : F →L[𝕜] G) : Submodule 𝕜 G :=
  T.range ⊔ T.rangeᗮ

/-- Definitional formula for `unboundedMoorePenroseDomain`. -/
theorem unboundedMoorePenroseDomain_def (T : F →L[𝕜] G) :
    unboundedMoorePenroseDomain T = T.range ⊔ T.rangeᗮ :=
  rfl

/-- Every element in the range of `T` belongs to `unboundedMoorePenroseDomain T`. -/
theorem mem_unboundedMoorePenroseDomain_of_mem_range (T : F →L[𝕜] G) {g : G}
    (hg : g ∈ T.range) :
    g ∈ unboundedMoorePenroseDomain T :=
  Submodule.mem_sup_left hg

/-- Every `T f` belongs to `unboundedMoorePenroseDomain T`. -/
@[simp]
theorem apply_mem_unboundedMoorePenroseDomain (T : F →L[𝕜] G) (f : F) :
    T f ∈ unboundedMoorePenroseDomain T :=
  mem_unboundedMoorePenroseDomain_of_mem_range T (LinearMap.mem_range_self _ f)

/-- Every vector orthogonal to `\mathrm{ran}\,T` belongs to `unboundedMoorePenroseDomain T`. -/
theorem mem_unboundedMoorePenroseDomain_of_mem_orthogonal_range (T : F →L[𝕜] G) {g : G}
    (hg : g ∈ T.rangeᗮ) :
    g ∈ unboundedMoorePenroseDomain T :=
  Submodule.mem_sup_right hg

/-- On complete Hilbert spaces, `D(T†) = \mathrm{ran}\,T + \mathrm{ker}\,T*`. -/
theorem unboundedMoorePenroseDomain_eq_range_sup_ker_adjoint [CompleteSpace F] [CompleteSpace G]
    (T : F →L[𝕜] G) :
    unboundedMoorePenroseDomain T = T.range ⊔ T.adjoint.ker := by
  rw [unboundedMoorePenroseDomain, T.orthogonal_range]

/-- Every vector in `\mathrm{ker}\,T*` belongs to `unboundedMoorePenroseDomain T`. -/
theorem mem_unboundedMoorePenroseDomain_of_mem_ker_adjoint [CompleteSpace F] [CompleteSpace G]
    (T : F →L[𝕜] G) {g : G} (hg : g ∈ T.adjoint.ker) :
    g ∈ unboundedMoorePenroseDomain T := by
  rw [unboundedMoorePenroseDomain_eq_range_sup_ker_adjoint]
  exact Submodule.mem_sup_right hg

private lemma topologicalClosure_range_orthogonal_eq (T : F →L[𝕜] G) :
    T.range.topologicalClosureᗮ = T.rangeᗮ := by
  refine le_antisymm (Submodule.orthogonal_le T.range.le_topologicalClosure) ?_
  intro z hz
  rw [Submodule.mem_orthogonal] at hz ⊢
  intro y hy
  have hcl : IsClosed {w : G | ⟪w, z⟫_𝕜 = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact closure_minimal (fun w hw ↦ hz w hw) hcl hy

/-- In a complete Hilbert codomain `G`, `unboundedMoorePenroseDomain T` is dense in `G`. -/
theorem dense_unboundedMoorePenroseDomain [CompleteSpace G] (T : F →L[𝕜] G) :
    Dense (unboundedMoorePenroseDomain T : Set G) := by
  rw [Metric.dense_iff]
  intro g ε hε
  let y : G := T.range.topologicalClosure.starProjection g
  let z : G := g - y
  have hy : y ∈ closure (T.range : Set G) := T.range.topologicalClosure.starProjection_apply_mem g
  have hz : z ∈ T.rangeᗮ := by
    rw [← topologicalClosure_range_orthogonal_eq]
    exact T.range.topologicalClosure.sub_starProjection_mem_orthogonal g
  obtain ⟨y', hy'R, hy'dist⟩ := Metric.mem_closure_iff.mp hy ε hε
  refine ⟨y' + z, ?_, Submodule.add_mem_sup hy'R hz⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hdiff : g - (y' + z) = y - y' := by dsimp only [y, z]; abel
  rwa [hdiff, ← dist_eq_norm]

/-- For every `g ∈ unboundedMoorePenroseDomain T`, the orthogonal projection of `g` onto
`\overline{\mathrm{ran}\,T}` belongs to `\mathrm{ran}\,T`. -/
theorem starProjection_topologicalClosure_range_mem_range [CompleteSpace G] (T : F →L[𝕜] G)
    {g : G} (hg : g ∈ unboundedMoorePenroseDomain T) :
    T.range.topologicalClosure.starProjection g ∈ T.range := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hg
  have hyK : y ∈ T.range.topologicalClosure := T.range.le_topologicalClosure hy
  have hzK : z ∈ T.range.topologicalClosureᗮ := by rwa [topologicalClosure_range_orthogonal_eq]
  rw [map_add, T.range.topologicalClosure.starProjection_eq_self_iff.mpr hyK,
    T.range.topologicalClosure.starProjection_apply_eq_zero_iff.mpr hzK, add_zero]
  exact hy

section CompleteBoth

variable [CompleteSpace F] [CompleteSpace G]

/-- The densely defined unbounded Moore–Penrose pseudoinverse `T† : G →ₗ.[𝕜] F` on
`D(T†) = \mathrm{ran}\,T + (\mathrm{ran}\,T)ᗮ`, sending `g` to the unique vector
`f ∈ (\mathrm{ker}\,T)ᗮ` whose image `T f` is the orthogonal projection of `g` onto
`\overline{\mathrm{ran}\,T}`. -/
def unboundedMoorePenrose (T : F →L[𝕜] G) : G →ₗ.[𝕜] F where
  domain := unboundedMoorePenroseDomain T
  toFun :=
    let e : T.kerᗮ ≃ₗ[𝕜] T.range :=
      LinearMap.kerComplementEquivRange (T : F →ₗ[𝕜] G) T.ker.isCompl_orthogonal.symm
    let projRange : unboundedMoorePenroseDomain T →ₗ[𝕜] T.range :=
      (T.range.topologicalClosure.starProjection.toLinearMap.comp
        (unboundedMoorePenroseDomain T).subtype).codRestrict T.range
        (fun g ↦ starProjection_topologicalClosure_range_mem_range T g.2)
    T.kerᗮ.subtype.comp (e.symm.toLinearMap.comp projRange)

@[simp, grind =]
theorem unboundedMoorePenrose_domain (T : F →L[𝕜] G) :
    (unboundedMoorePenrose T).domain = unboundedMoorePenroseDomain T :=
  rfl

/-- Every value of `unboundedMoorePenrose T` lies in `(\mathrm{ker}\,T)ᗮ`. -/
theorem unboundedMoorePenrose_apply_mem_ker_orthogonal (T : F →L[𝕜] G)
    (g : (unboundedMoorePenrose T).domain) :
    unboundedMoorePenrose T g ∈ T.kerᗮ :=
  Subtype.coe_prop _

/-- Applying `T` to `unboundedMoorePenrose T g` recovers the orthogonal projection of `g` onto
`\overline{\mathrm{ran}\,T}`. -/
theorem apply_unboundedMoorePenrose (T : F →L[𝕜] G) (g : (unboundedMoorePenrose T).domain) :
    T (unboundedMoorePenrose T g) = T.range.topologicalClosure.starProjection (g : G) := by
  let e : T.kerᗮ ≃ₗ[𝕜] T.range :=
    LinearMap.kerComplementEquivRange (T : F →ₗ[𝕜] G) T.ker.isCompl_orthogonal.symm
  let y : T.range := ⟨T.range.topologicalClosure.starProjection (g : G),
    starProjection_topologicalClosure_range_mem_range T g.2⟩
  change T ((e.symm y : T.kerᗮ) : F) = T.range.topologicalClosure.starProjection (g : G)
  have he : T ((e.symm y : T.kerᗮ) : F) = (e (e.symm y) : G) :=
    (LinearMap.kerComplementEquivRange_apply_coe (T : F →ₗ[𝕜] G)
      T.ker.isCompl_orthogonal.symm (e.symm y)).symm
  rw [he, e.apply_symm_apply]

/-- Characterization of `f = unboundedMoorePenrose T g`: `f` is the unique element of
`(\mathrm{ker}\,T)ᗮ` whose image `T f` equals the orthogonal projection of `g` onto
`\overline{\mathrm{ran}\,T}`. -/
theorem unboundedMoorePenrose_apply_eq_iff (T : F →L[𝕜] G)
    (g : (unboundedMoorePenrose T).domain) (f : F) :
    f = unboundedMoorePenrose T g ↔
      f ∈ T.kerᗮ ∧ T f = T.range.topologicalClosure.starProjection (g : G) := by
  constructor
  · rintro rfl
    exact ⟨unboundedMoorePenrose_apply_mem_ker_orthogonal T g, apply_unboundedMoorePenrose T g⟩
  · rintro ⟨hf, hTf⟩
    have hdiff_ker : f - unboundedMoorePenrose T g ∈ T.ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hTf,
        apply_unboundedMoorePenrose T g, sub_self]
    have hdiff_orth : f - unboundedMoorePenrose T g ∈ T.kerᗮ :=
      Submodule.sub_mem _ hf (unboundedMoorePenrose_apply_mem_ker_orthogonal T g)
    exact sub_eq_zero.mp
      (Submodule.disjoint_def.mp T.ker.orthogonal_disjoint.symm _ hdiff_orth hdiff_ker)

/-- On `(\mathrm{ker}\,T)ᗮ`, `unboundedMoorePenrose T` is a left inverse of `T`. -/
theorem unboundedMoorePenrose_apply_range_of_mem_ker_orthogonal (T : F →L[𝕜] G) {f : F}
    (hf : f ∈ T.kerᗮ) :
    unboundedMoorePenrose T ⟨T f, apply_mem_unboundedMoorePenroseDomain T f⟩ = f := by
  symm
  rw [unboundedMoorePenrose_apply_eq_iff]
  refine ⟨hf, ?_⟩
  have hmem : T f ∈ T.range.topologicalClosure :=
    T.range.le_topologicalClosure (LinearMap.mem_range_self _ f)
  exact (T.range.topologicalClosure.starProjection_eq_self_iff.mpr hmem).symm

/-- When `T` is injective, `unboundedMoorePenrose T` is a left inverse of `T` on all of `F`. -/
@[simp]
theorem unboundedMoorePenrose_apply_range_of_injective (T : F →L[𝕜] G)
    (hT : Function.Injective T) (f : F) :
    unboundedMoorePenrose T ⟨T f, apply_mem_unboundedMoorePenroseDomain T f⟩ = f := by
  apply unboundedMoorePenrose_apply_range_of_mem_ker_orthogonal
  have hker : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr hT
  rw [hker, Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

/-- `unboundedMoorePenrose T` vanishes on `(\mathrm{ran}\,T)ᗮ`. -/
theorem unboundedMoorePenrose_apply_eq_zero_of_mem_orthogonal_range (T : F →L[𝕜] G) {g : G}
    (hg : g ∈ T.rangeᗮ) :
    unboundedMoorePenrose T ⟨g, mem_unboundedMoorePenroseDomain_of_mem_orthogonal_range T hg⟩ =
      0 := by
  symm
  rw [unboundedMoorePenrose_apply_eq_iff]
  refine ⟨Submodule.zero_mem _, ?_⟩
  have hgK : g ∈ T.range.topologicalClosureᗮ := by rwa [topologicalClosure_range_orthogonal_eq]
  rw [map_zero, T.range.topologicalClosure.starProjection_apply_eq_zero_iff.mpr hgK]

/-- `unboundedMoorePenrose T` vanishes on `\mathrm{ker}\,T*`. -/
theorem unboundedMoorePenrose_apply_eq_zero_of_mem_ker_adjoint (T : F →L[𝕜] G) {g : G}
    (hg : g ∈ T.adjoint.ker) :
    unboundedMoorePenrose T ⟨g, mem_unboundedMoorePenroseDomain_of_mem_ker_adjoint T hg⟩ = 0 := by
  have hg' : g ∈ T.rangeᗮ := by rwa [T.orthogonal_range]
  exact unboundedMoorePenrose_apply_eq_zero_of_mem_orthogonal_range T hg'

/-- Least-squares optimality: for every `g ∈ D(T†)`, `unboundedMoorePenrose T g` minimizes the
residual norm `‖T h - g‖` over `h : F`. -/
theorem isLeastSquares_unboundedMoorePenrose (T : F →L[𝕜] G)
    (g : (unboundedMoorePenrose T).domain) (h : F) :
    ‖T (unboundedMoorePenrose T g) - (g : G)‖ ≤ ‖T h - (g : G)‖ := by
  let y : G := T (unboundedMoorePenrose T g)
  have hres_orth : (g : G) - y ∈ T.rangeᗮ := by
    rw [← topologicalClosure_range_orthogonal_eq, show y = _ from apply_unboundedMoorePenrose T g]
    exact T.range.topologicalClosure.sub_starProjection_mem_orthogonal (g : G)
  have hortho : ⟪(g : G) - y, y - T h⟫_𝕜 = 0 := by
    refine (Submodule.mem_orthogonal' _ _).mp hres_orth _ ?_
    rw [← map_sub]
    exact LinearMap.mem_range_self _ _
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ((g : G) - y) (y - T h) hortho
  rw [sub_add_sub_cancel] at hpyth
  rw [norm_sub_rev (T _) (g : G), norm_sub_rev (T h) (g : G)]
  nlinarith [norm_nonneg ((g : G) - y), norm_nonneg ((g : G) - T h), sq_nonneg ‖y - T h‖, hpyth]

/-- Minimum-norm optimality: every least-squares solution `h` for `g ∈ D(T†)` satisfies
`‖unboundedMoorePenrose T g‖ ≤ ‖h‖`. -/
theorem norm_unboundedMoorePenrose_le_of_isLeastSquares (T : F →L[𝕜] G)
    (g : (unboundedMoorePenrose T).domain) {h : F}
    (hh : ∀ z : F, ‖T h - (g : G)‖ ≤ ‖T z - (g : G)‖) :
    ‖unboundedMoorePenrose T g‖ ≤ ‖h‖ := by
  let f₀ : F := unboundedMoorePenrose T g
  have hle : ‖T h - (g : G)‖ ≤ ‖T f₀ - (g : G)‖ := hh f₀
  have hres_orth : (g : G) - T f₀ ∈ T.rangeᗮ := by
    rw [← topologicalClosure_range_orthogonal_eq, apply_unboundedMoorePenrose T g]
    exact T.range.topologicalClosure.sub_starProjection_mem_orthogonal (g : G)
  have hortho₁ : ⟪(g : G) - T f₀, T f₀ - T h⟫_𝕜 = 0 := by
    refine (Submodule.mem_orthogonal' _ _).mp hres_orth _ ?_
    rw [← map_sub]
    exact LinearMap.mem_range_self _ _
  have hpyth₁ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    ((g : G) - T f₀) (T f₀ - T h) hortho₁
  rw [sub_add_sub_cancel, norm_sub_rev (g : G) (T f₀), norm_sub_rev (g : G) (T h)] at hpyth₁
  have hTh_eq : T f₀ - T h = 0 := by
    have hsq_le : ‖T h - (g : G)‖ ^ 2 ≤ ‖T f₀ - (g : G)‖ ^ 2 := by
      nlinarith [norm_nonneg (T h - (g : G)), norm_nonneg (T f₀ - (g : G))]
    have h0 : ‖T f₀ - T h‖ = 0 := by
      nlinarith [norm_nonneg (T f₀ - T h), sq_nonneg ‖T f₀ - T h‖, hpyth₁]
    exact norm_eq_zero.mp h0
  have hker : h - f₀ ∈ T.ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero.mp hTh_eq, sub_self]
  have hortho₂ : ⟪f₀, h - f₀⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal' _ _).mp
      (unboundedMoorePenrose_apply_mem_ker_orthogonal T g) _ hker
  have hpyth₂ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero f₀ (h - f₀) hortho₂
  rw [add_sub_cancel] at hpyth₂
  nlinarith [norm_nonneg f₀, norm_nonneg h, sq_nonneg ‖h - f₀‖, hpyth₂]

/-! #### Ill-posedness equivalences -/

/-- For an injective bounded operator `T : F →L[𝕜] G` between complete Hilbert spaces, `T` is
bounded below by a positive constant if and only if `\mathrm{ran}\,T` is closed in `G`. -/
theorem antilipschitz_iff_isClosed_range_of_injective (T : F →L[𝕜] G)
    (hT : Function.Injective T) :
    (∃ c > 0, ∀ f : F, c * ‖f‖ ≤ ‖T f‖) ↔ IsClosed (T.range : Set G) := by
  constructor
  · rintro ⟨c, hc, hbound⟩
    have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) T := by
      refine AddMonoidHomClass.antilipschitz_of_bound T fun f ↦ ?_
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)]
      exact (le_inv_mul_iff₀ hc).mpr (hbound f)
    have hrng : (T.range : Set G) = Set.range T := rfl
    rw [hrng]
    exact (hanti.isUniformInducing T.uniformContinuous).isComplete_range.isClosed
  · intro hclosed
    let _ : CompleteSpace T.range := hclosed.completeSpace_coe
    have hker : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr hT
    have horth : T.kerᗮ = ⊤ := by rw [hker, Submodule.bot_orthogonal_eq_top]
    let e0 : (⊤ : Submodule 𝕜 F) ≃L[𝕜] F :=
      ({ Submodule.topEquiv with norm_map' := fun _ ↦ rfl } :
        (⊤ : Submodule 𝕜 F) ≃ₗᵢ[𝕜] F).toContinuousLinearEquiv
    let e1 : T.kerᗮ ≃L[𝕜] (⊤ : Submodule 𝕜 F) :=
      (LinearIsometryEquiv.ofEq _ _ horth).toContinuousLinearEquiv
    let e : F ≃L[𝕜] T.range :=
      (e1.trans e0).symm.trans (T.orthogonalKerEquivRange hclosed)
    let M : ℝ := max ‖(e.symm : T.range →L[𝕜] F)‖ 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨M⁻¹, inv_pos.mpr hM, fun f ↦ (inv_mul_le_iff₀ hM).mpr ?_⟩
    have hef : (e f : G) = T f := by
      have h1 := T.orthogonalKerEquivRange_apply hclosed ((e1.trans e0).symm f)
      have h2 : (((e1.trans e0).symm f : T.kerᗮ) : F) = f := rfl
      exact h1.trans (congrArg T h2)
    calc ‖f‖ = ‖e.symm (e f)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖(e.symm : T.range →L[𝕜] F)‖ * ‖e f‖ := (e.symm : T.range →L[𝕜] F).le_opNorm (e f)
      _ ≤ M * ‖(e f : G)‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ = M * ‖T f‖ := by rw [hef]

/-- On a nontrivial Hilbert domain `F`, an injective bounded operator `T : F →L[𝕜] G` satisfies
`minModulus T = 0` if and only if `\mathrm{ran}\,T` is not closed in `G`. -/
theorem minModulus_eq_zero_iff_not_isClosed_range [Nontrivial F] (T : F →L[𝕜] G)
    (hT : Function.Injective T) :
    minModulus T = 0 ↔ ¬ IsClosed (T.range : Set G) := by
  rw [minModulus_eq_zero_iff_not_antilipschitz, antilipschitz_iff_isClosed_range_of_injective T hT]

/-- The range of `T : F →L[𝕜] G` fails to be closed in `G` if and only if the unbounded
Moore–Penrose pseudoinverse `unboundedMoorePenrose T` is unbounded on `D(T†)`. -/
theorem not_isClosed_range_iff_unbounded_moorePenrose (T : F →L[𝕜] G) :
    ¬ IsClosed (T.range : Set G) ↔
      ¬ ∃ C ≥ 0, ∀ g : unboundedMoorePenroseDomain T,
        ‖unboundedMoorePenrose T g‖ ≤ C * ‖(g : G)‖ := by
  refine not_congr ⟨fun hclosed ↦ ?_, fun ⟨C, hC, hbound⟩ ↦ ?_⟩
  · let _ : CompleteSpace T.range := hclosed.completeSpace_coe
    let e : T.kerᗮ ≃L[𝕜] T.range := T.orthogonalKerEquivRange hclosed
    refine ⟨‖(e.symm : T.range →L[𝕜] T.kerᗮ)‖, norm_nonneg _, fun g ↦ ?_⟩
    let y : T.range := ⟨T.range.topologicalClosure.starProjection (g : G),
      starProjection_topologicalClosure_range_mem_range T g.2⟩
    have heq : unboundedMoorePenrose T g = (e.symm y : F) := by
      symm
      rw [unboundedMoorePenrose_apply_eq_iff T g]
      exact ⟨(e.symm y).2, T.orthogonalKerEquivRange_symm_apply hclosed y⟩
    calc ‖unboundedMoorePenrose T g‖
        = ‖e.symm y‖ := by rw [heq]; rfl
      _ ≤ ‖(e.symm : T.range →L[𝕜] T.kerᗮ)‖ * ‖y‖ := (e.symm : T.range →L[𝕜] T.kerᗮ).le_opNorm y
      _ ≤ ‖(e.symm : T.range →L[𝕜] T.kerᗮ)‖ * ‖(g : G)‖ :=
          mul_le_mul_of_nonneg_left
            (T.range.topologicalClosure.norm_starProjection_apply_le (g : G)) (norm_nonneg _)
  · let T₀ : T.kerᗮ →L[𝕜] G := T.comp T.kerᗮ.subtypeL
    have hT₀_inj : Function.Injective T₀ := fun u v huv ↦ by
      have hker : (u : F) - (v : F) ∈ T.ker := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
        exact sub_eq_zero.mpr huv
      have horth : (u : F) - (v : F) ∈ T.kerᗮ := Submodule.sub_mem _ u.2 v.2
      exact Subtype.ext (sub_eq_zero.mp
        (Submodule.disjoint_def.mp T.ker.orthogonal_disjoint.symm _ horth hker))
    have hT₀_bound : ∀ u : T.kerᗮ, (C + 1)⁻¹ * ‖u‖ ≤ ‖T₀ u‖ := fun u ↦ by
      have hpos : 0 < C + 1 := by linarith
      have hu := hbound ⟨T (u : F), apply_mem_unboundedMoorePenroseDomain T (u : F)⟩
      have hval := unboundedMoorePenrose_apply_range_of_mem_ker_orthogonal T u.2
      have hu0 : ‖(u : F)‖ ≤ C * ‖T (u : F)‖ := by
        calc ‖(u : F)‖ = ‖unboundedMoorePenrose T
              ⟨T (u : F), apply_mem_unboundedMoorePenroseDomain T (u : F)⟩‖ := by rw [hval]
          _ ≤ C * ‖T (u : F)‖ := hu
      refine (inv_mul_le_iff₀ hpos).mpr ?_
      calc ‖(u : F)‖ ≤ C * ‖T (u : F)‖ := hu0
        _ ≤ (C + 1) * ‖T₀ u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hclosed₀ : IsClosed (T₀.range : Set G) :=
      (antilipschitz_iff_isClosed_range_of_injective T₀ hT₀_inj).mp
        ⟨(C + 1)⁻¹, inv_pos.mpr (by linarith), hT₀_bound⟩
    have hrng : T.range = T₀.range := by
      refine le_antisymm ?_ (by rintro _ ⟨u, rfl⟩; exact ⟨(u : F), rfl⟩)
      rintro _ ⟨f, rfl⟩
      refine ⟨T.kerᗮ.orthogonalProjectionOnto f, ?_⟩
      change T (T.kerᗮ.orthogonalProjectionOnto f : F) = T f
      rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
        map_sub]
      have hker : T.ker.starProjection f ∈ T.ker := T.ker.starProjection_apply_mem f
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hker
      rw [hker, sub_zero]
    rwa [hrng]

/-- On a nontrivial Hilbert domain `F`, an injective bounded operator `T : F →L[𝕜] G` satisfies
`minModulus T = 0` if and only if `unboundedMoorePenrose T` is unbounded on `D(T†)`. -/
theorem minModulus_eq_zero_iff_unbounded_moorePenrose [Nontrivial F] (T : F →L[𝕜] G)
    (hT : Function.Injective T) :
    minModulus T = 0 ↔
      ¬ ∃ C ≥ 0, ∀ g : unboundedMoorePenroseDomain T,
        ‖unboundedMoorePenrose T g‖ ≤ C * ‖(g : G)‖ :=
  (minModulus_eq_zero_iff_not_isClosed_range T hT).trans
    (not_isClosed_range_iff_unbounded_moorePenrose T)

end CompleteBoth

end UnboundedMoorePenrose

/-! ### Part 3: Regularization of `T†` and Engl–Hanke–Neubauer pointwise criterion -/

section RegularizationAux

private lemma bddAbove_and_tendsto_sSup_closedBall_iff {G : Type*} [SeminormedAddCommGroup G]
    (g : G) (φ : ℝ → G → ℝ) (hφ : ∀ δ > 0, ∀ gδ : G, 0 ≤ φ δ gδ) :
    ((∀ᶠ δ in 𝓝[>] (0 : ℝ), BddAbove (φ δ '' Metric.closedBall g δ)) ∧
      Tendsto (fun δ : ℝ ↦ sSup (φ δ '' Metric.closedBall g δ)) (𝓝[>] (0 : ℝ)) (𝓝 0)) ↔
    (∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ gδ : G, ‖gδ - g‖ ≤ δ → φ δ gδ < ε) := by
  constructor
  · rintro ⟨hbdd, htend⟩ ε hε
    filter_upwards [hbdd, htend.eventually (Iio_mem_nhds hε)] with δ hδ_bdd hδ_lt gδ hgδ
    have hmem : gδ ∈ Metric.closedBall g δ := by rwa [Metric.mem_closedBall, dist_eq_norm]
    exact (le_csSup hδ_bdd ⟨gδ, hmem, rfl⟩).trans_lt hδ_lt
  · intro hunif
    refine ⟨?_, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    · filter_upwards [hunif 1 zero_lt_one] with δ hδ
      refine ⟨1, ?_⟩
      rintro _ ⟨gδ, hgδ, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hgδ
      exact (hδ gδ hgδ).le
    · filter_upwards [self_mem_nhdsWithin, hunif (ε / 2) (half_pos hε)] with δ hδ_pos hδ
      have hpos : (0 : ℝ) < δ := hδ_pos
      have hg_mem : g ∈ Metric.closedBall g δ := Metric.mem_closedBall_self hpos.le
      have hbdd : BddAbove (φ δ '' Metric.closedBall g δ) := by
        refine ⟨ε / 2, ?_⟩
        rintro _ ⟨gδ, hgδ, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at hgδ
        exact (hδ gδ hgδ).le
      have hle : sSup (φ δ '' Metric.closedBall g δ) ≤ ε / 2 := by
        refine csSup_le ⟨φ δ g, g, hg_mem, rfl⟩ ?_
        rintro _ ⟨gδ, hgδ, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at hgδ
        exact (hδ gδ hgδ).le
      have hge : 0 ≤ sSup (φ δ '' Metric.closedBall g δ) :=
        (hφ δ hpos g).trans (le_csSup hbdd ⟨g, hg_mem, rfl⟩)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hge]
      linarith

end RegularizationAux

section Regularization

variable {𝕜 F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- A family `R : ℝ → (G →L[𝕜] F)` of bounded linear operators is a regularization of
`unboundedMoorePenrose T` if there exists a strictly positive parameter choice rule
`α : ℝ → G → ℝ` (for `δ ≥ 0`) such that, for every `g ∈ D(T†)`, both `\sup |α(δ, g^δ)|` and
`\sup ‖R_{α(δ, g^δ)} g^δ - T† g‖` over `‖g^δ - g‖ ≤ δ` are eventually bounded above and converge
to `0` as `δ ↓ 0`. -/
def IsRegularization (T : F →L[𝕜] G) (R : ℝ → (G →L[𝕜] F)) : Prop :=
  ∃ α : ℝ → G → ℝ,
    (∀ δ ≥ 0, ∀ gδ : G, 0 < α δ gδ) ∧
    ∀ (g : G) (hg : g ∈ unboundedMoorePenroseDomain T),
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), BddAbove ((fun gδ : G ↦ |α δ gδ|) '' Metric.closedBall g δ)) ∧
      Tendsto (fun δ : ℝ ↦ sSup ((fun gδ : G ↦ |α δ gδ|) '' Metric.closedBall g δ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ᶠ δ in 𝓝[>] (0 : ℝ),
        BddAbove ((fun gδ : G ↦ ‖R (α δ gδ) gδ - unboundedMoorePenrose T ⟨g, hg⟩‖) ''
          Metric.closedBall g δ)) ∧
      Tendsto
        (fun δ : ℝ ↦ sSup ((fun gδ : G ↦ ‖R (α δ gδ) gδ - unboundedMoorePenrose T ⟨g, hg⟩‖) ''
          Metric.closedBall g δ))
        (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- Definitional unfolding of `IsRegularization`. -/
theorem isRegularization_def (T : F →L[𝕜] G) (R : ℝ → (G →L[𝕜] F)) :
    IsRegularization T R ↔
      ∃ α : ℝ → G → ℝ,
        (∀ δ ≥ 0, ∀ gδ : G, 0 < α δ gδ) ∧
        ∀ (g : G) (hg : g ∈ unboundedMoorePenroseDomain T),
          (∀ᶠ δ in 𝓝[>] (0 : ℝ), BddAbove ((fun gδ : G ↦ |α δ gδ|) '' Metric.closedBall g δ)) ∧
          Tendsto (fun δ : ℝ ↦ sSup ((fun gδ : G ↦ |α δ gδ|) '' Metric.closedBall g δ))
            (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
          (∀ᶠ δ in 𝓝[>] (0 : ℝ),
            BddAbove ((fun gδ : G ↦ ‖R (α δ gδ) gδ - unboundedMoorePenrose T ⟨g, hg⟩‖) ''
              Metric.closedBall g δ)) ∧
          Tendsto
            (fun δ : ℝ ↦ sSup
              ((fun gδ : G ↦ ‖R (α δ gδ) gδ - unboundedMoorePenrose T ⟨g, hg⟩‖) ''
                Metric.closedBall g δ))
            (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  Iff.rfl

/-- Uniform `ε`-`δ` characterization of `IsRegularization` free of `sSup`. -/
theorem isRegularization_iff_uniform (T : F →L[𝕜] G) (R : ℝ → (G →L[𝕜] F)) :
    IsRegularization T R ↔
      ∃ α : ℝ → G → ℝ,
        (∀ δ ≥ 0, ∀ gδ : G, 0 < α δ gδ) ∧
        ∀ (g : G) (hg : g ∈ unboundedMoorePenroseDomain T),
          (∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ gδ : G, ‖gδ - g‖ ≤ δ → |α δ gδ| < ε) ∧
          (∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ gδ : G,
            ‖gδ - g‖ ≤ δ → ‖R (α δ gδ) gδ - unboundedMoorePenrose T ⟨g, hg⟩‖ < ε) := by
  rw [isRegularization_def]
  refine exists_congr fun α ↦ and_congr_right fun _ ↦
    forall_congr' fun g ↦ forall_congr' fun hg ↦ ?_
  have h1 := bddAbove_and_tendsto_sSup_closedBall_iff g (fun δ gδ ↦ |α δ gδ|)
    (fun _ _ _ ↦ abs_nonneg _)
  have h2 := bddAbove_and_tendsto_sSup_closedBall_iff g
    (fun δ gδ ↦ ‖R (α δ gδ) gδ - unboundedMoorePenrose T ⟨g, hg⟩‖)
    (fun _ _ _ ↦ norm_nonneg _)
  tauto

/-- **Engl–Hanke–Neubauer pointwise regularization criterion.** Every family `R : ℝ → (G →L[𝕜] F)`
of bounded linear operators converging pointwise as `α ↓ 0` to `unboundedMoorePenrose T` on
`D(T†)` is a regularization of `T†` via an a priori parameter choice rule `α(δ)` independent of
`g` and `g^δ`. -/
theorem isRegularization_of_tendsto_unboundedMoorePenrose (T : F →L[𝕜] G)
    (R : ℝ → (G →L[𝕜] F))
    (hR : ∀ (g : G) (hg : g ∈ unboundedMoorePenroseDomain T),
      Tendsto (fun α : ℝ ↦ R α g) (𝓝[>] (0 : ℝ))
        (𝓝 (unboundedMoorePenrose T ⟨g, hg⟩))) :
    IsRegularization T R := by
  classical
  let αSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hαSeq_pos : ∀ n : ℕ, 0 < αSeq n := fun n ↦ by dsimp only [αSeq]; positivity
  have hαSeq_tendsto : Tendsto αSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let δSeq : ℕ → ℝ := fun n ↦
    Nat.rec 1 (fun k prev ↦ min (prev / 2) (1 / (((k : ℝ) + 1) * (‖R (αSeq (k + 1))‖ + 1)))) n
  have hδSeq_succ : ∀ k : ℕ,
      δSeq (k + 1) =
        min (δSeq k / 2) (1 / (((k : ℝ) + 1) * (‖R (αSeq (k + 1))‖ + 1))) := fun _ ↦ rfl
  have hδSeq_pos : ∀ n : ℕ, 0 < δSeq n := fun n ↦ by
    induction n with
    | zero => exact zero_lt_one
    | succ k ih =>
      rw [hδSeq_succ]
      have h1 : 0 < (k : ℝ) + 1 := by positivity
      have h2 : 0 < ‖R (αSeq (k + 1))‖ + 1 := by linarith [norm_nonneg (R (αSeq (k + 1)))]
      exact lt_min (half_pos ih) (by positivity)
  have hδSeq_strictAnti : StrictAnti δSeq :=
    strictAnti_nat_of_succ_lt fun k ↦ by
      rw [hδSeq_succ]
      exact (min_le_left _ _).trans_lt (half_lt_self (hδSeq_pos k))
  have hδSeq_le_pow : ∀ n : ℕ, δSeq n ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hδSeq_succ, pow_succ]
      calc min (δSeq k / 2) _ ≤ δSeq k / 2 := min_le_left _ _
        _ ≤ (1 / 2 : ℝ) ^ k * (1 / 2) := by linarith
  have hδSeq_tendsto : Tendsto δSeq atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
      (fun n ↦ (hδSeq_pos n).le) hδSeq_le_pow
  have hEx : ∀ {δ : ℝ}, 0 < δ → ∃ N : ℕ, δSeq N < δ := fun {δ} hδ ↦
    (hδSeq_tendsto.eventually (Iio_mem_nhds hδ)).exists
  let decCond : ∀ δ : ℝ, Decidable (0 < δ ∧ δ ≤ δSeq 1) := fun _ ↦ Classical.propDecidable _
  let findIdx : ∀ {δ : ℝ}, 0 < δ → ℕ := fun {δ} hδ ↦
    @Nat.find (fun n ↦ δSeq n < δ) (Classical.decPred _) (hEx hδ)
  let idx : ℝ → ℕ := fun δ ↦ @dite ℕ (0 < δ ∧ δ ≤ δSeq 1) (decCond δ)
    (fun h ↦ findIdx h.1 - 1) (fun _ ↦ 0)
  let αRule : ℝ → G → ℝ := fun δ _ ↦ @ite ℝ (0 < δ ∧ δ ≤ δSeq 1) (decCond δ) (αSeq (idx δ)) 1
  have hαRule_pos : ∀ δ : ℝ, ∀ gδ : G, 0 < αRule δ gδ := fun δ _ ↦ by
    dsimp only [αRule]
    split_ifs
    · exact hαSeq_pos _
    · exact zero_lt_one
  have hidx_ge : ∀ {δ : ℝ} {m : ℕ}, 0 < δ → δ < δSeq (m + 1) →
      (0 < δ ∧ δ ≤ δSeq 1) ∧ m + 1 ≤ idx δ ∧ δ ≤ δSeq (idx δ) := by
    intro δ m hδ_pos hδ_lt
    have hm_le : δSeq (m + 1) ≤ δSeq 1 :=
      hδSeq_strictAnti.antitone (Nat.succ_le_succ (Nat.zero_le m))
    have hcond : 0 < δ ∧ δ ≤ δSeq 1 := ⟨hδ_pos, (hδ_lt.trans_le hm_le).le⟩
    have hfind_ge : m + 2 ≤ findIdx hcond.1 := by
      dsimp only [findIdx]
      rw [@Nat.le_find_iff (fun n ↦ δSeq n < δ) (Classical.decPred _)]
      intro k hk
      exact not_lt.mpr
        ((hδ_lt.trans_le (hδSeq_strictAnti.antitone (Nat.lt_succ_iff.mp hk))).le)
    have hidx_eq : idx δ = findIdx hcond.1 - 1 := by dsimp only [idx]; split_ifs; rfl
    have hge : m + 1 ≤ idx δ := by omega
    have hpred_lt : findIdx hcond.1 - 1 < findIdx hcond.1 := by omega
    have hle_δ : δ ≤ δSeq (idx δ) := by
      rw [hidx_eq]
      exact not_lt.mp
        (@Nat.find_min (fun n ↦ δSeq n < δ) (Classical.decPred _) (hEx hcond.1) _ hpred_lt)
    exact ⟨hcond, hge, hle_δ⟩
  have hidx_tendsto : Tendsto idx (𝓝[>] (0 : ℝ)) atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    filter_upwards [Ioo_mem_nhdsGT (hδSeq_pos (M + 1))] with δ hδ
    have ⟨_, hge, _⟩ := hidx_ge hδ.1 hδ.2
    omega
  have hαRule_eq_ev : (fun δ : ℝ ↦ αRule δ (0 : G)) =ᶠ[𝓝[>] (0 : ℝ)] (αSeq ∘ idx) := by
    filter_upwards [Ioo_mem_nhdsGT (hδSeq_pos 1)] with δ hδ
    have hcond : 0 < δ ∧ δ ≤ δSeq 1 := ⟨hδ.1, hδ.2.le⟩
    dsimp only [αRule, Function.comp_apply]; split_ifs; rfl
  have hαRule_tendsto_zero : Tendsto (fun δ : ℝ ↦ αRule δ (0 : G)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (hαSeq_tendsto.comp hidx_tendsto).congr' hαRule_eq_ev.symm
  have hαRule_tendsto_gt : Tendsto (fun δ : ℝ ↦ αRule δ (0 : G)) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hαRule_tendsto_zero, Eventually.of_forall fun δ ↦ hαRule_pos δ 0⟩
  have hprod_bound : ∀ {δ : ℝ}, 0 < δ → δ < δSeq 1 →
      ‖R (αRule δ (0 : G))‖ * δ ≤ 1 / (idx δ : ℝ) := by
    intro δ hδ_pos hδ_lt
    have ⟨hcond, hge1, hle_δ⟩ := hidx_ge (m := 0) hδ_pos hδ_lt
    have hrule : αRule δ (0 : G) = αSeq (idx δ) := by dsimp only [αRule]; split_ifs; rfl
    rw [hrule]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, idx δ = k + 1 := ⟨idx δ - 1, by omega⟩
    rw [hk] at hle_δ ⊢
    have hδ_le : δ ≤ 1 / (((k : ℝ) + 1) * (‖R (αSeq (k + 1))‖ + 1)) :=
      hle_δ.trans (by rw [hδSeq_succ]; exact min_le_right _ _)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hR1_pos : (0 : ℝ) < ‖R (αSeq (k + 1))‖ + 1 := by
      linarith [norm_nonneg (R (αSeq (k + 1)))]
    calc ‖R (αSeq (k + 1))‖ * δ
        ≤ (‖R (αSeq (k + 1))‖ + 1) * δ :=
          mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      _ ≤ (‖R (αSeq (k + 1))‖ + 1) * (1 / (((k : ℝ) + 1) * (‖R (αSeq (k + 1))‖ + 1))) :=
          mul_le_mul_of_nonneg_left hδ_le hR1_pos.le
      _ = 1 / ((k + 1 : ℕ) : ℝ) := by field_simp [hk1_pos.ne', hR1_pos.ne']; push_cast; ring
  rw [isRegularization_iff_uniform]
  refine ⟨αRule, fun δ _ gδ ↦ hαRule_pos δ gδ, fun g hg ↦ ⟨?_, ?_⟩⟩
  · intro ε hε
    filter_upwards [hαRule_tendsto_zero.eventually (Metric.ball_mem_nhds 0 hε)] with δ hδ gδ _
    change |αRule δ 0| < ε
    simpa [Real.dist_eq] using hδ
  · intro ε hε
    have hpoint := (hR g hg).comp hαRule_tendsto_gt
    have hev₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ‖R (αRule δ (0 : G)) g - unboundedMoorePenrose T ⟨g, hg⟩‖ < ε / 2 := by
      filter_upwards [hpoint.eventually
        (Metric.ball_mem_nhds (unboundedMoorePenrose T ⟨g, hg⟩) (half_pos hε))] with δ hδ
      rwa [← dist_eq_norm]
    have hinv_tendsto : Tendsto (fun δ : ℝ ↦ 1 / (idx δ : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hidx_tendsto
    filter_upwards [Ioo_mem_nhdsGT (hδSeq_pos 1), hev₁,
      hinv_tendsto.eventually (Iio_mem_nhds (half_pos hε))] with δ hδ h1 h2 gδ hgδ
    change ‖R (αRule δ 0) gδ - unboundedMoorePenrose T ⟨g, hg⟩‖ < ε
    have hsplit : R (αRule δ 0) gδ - unboundedMoorePenrose T ⟨g, hg⟩ =
        R (αRule δ 0) (gδ - g) + (R (αRule δ 0) g - unboundedMoorePenrose T ⟨g, hg⟩) := by
      rw [map_sub, sub_add_sub_cancel]
    calc ‖R (αRule δ 0) gδ - unboundedMoorePenrose T ⟨g, hg⟩‖
        ≤ ‖R (αRule δ 0) (gδ - g)‖ +
            ‖R (αRule δ 0) g - unboundedMoorePenrose T ⟨g, hg⟩‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖R (αRule δ 0)‖ * δ +
            ‖R (αRule δ 0) g - unboundedMoorePenrose T ⟨g, hg⟩‖ := by
          gcongr
          exact ((R (αRule δ 0)).le_opNorm (gδ - g)).trans
            (mul_le_mul_of_nonneg_left hgδ (norm_nonneg _))
      _ ≤ 1 / (idx δ : ℝ) +
            ‖R (αRule δ 0) g - unboundedMoorePenrose T ⟨g, hg⟩‖ := by
          gcongr; exact hprod_bound hδ.1 hδ.2
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := add_halves ε

end Regularization

/-! ### Part 4: Singular value expansion and structural identities -/

section SingularValueExpansionDef

variable {𝕜 F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- A singular value expansion `T = W [σ] V*` of a bounded linear operator `T : F →L[𝕜] G` between
Hilbert spaces, consisting of a second-countable Borel space `(M, μ)` with `σ`-finite measure, a
unitary equivalence `V : Lp 𝕜 2 μ ≃ₗᵢ[𝕜] F`, a linear isometry `W : Lp 𝕜 2 μ →ₗᵢ[𝕜] G` with range
`\overline{\mathrm{ran}\,T}`, and an essentially bounded measurable multiplier `σ : M → ℝ` that is
`μ`-almost everywhere strictly positive. -/
structure SingularValueExpansion (T : F →L[𝕜] G) where
  /-- Underlying second-countable Borel index space. -/
  M : Type
  /-- Topology on `M`. -/
  [topSpace : TopologicalSpace M]
  /-- Second-countability of the topology on `M`. -/
  [secondCountable : SecondCountableTopology M]
  /-- Measurable space structure on `M`. -/
  [measSpace : MeasurableSpace M]
  /-- Compatibility of `measSpace` with the Borel `σ`-algebra on `M`. -/
  [borelSpace : BorelSpace M]
  /-- `σ`-finite Borel measure on `M`. -/
  μ : Measure M
  /-- `σ`-finiteness of `μ`. -/
  [sigmaFinite : SigmaFinite μ]
  /-- Unitary equivalence `V : Lp 𝕜 2 μ ≃ₗᵢ[𝕜] F`. -/
  V : Lp 𝕜 2 μ ≃ₗᵢ[𝕜] F
  /-- Linear isometry `W : Lp 𝕜 2 μ →ₗᵢ[𝕜] G`. -/
  W : Lp 𝕜 2 μ →ₗᵢ[𝕜] G
  /-- Singular-value multiplier function `σ : M → ℝ`. -/
  σ : M → ℝ
  /-- Measurability of `σ`. -/
  measurable_σ : Measurable σ
  /-- Essential boundedness `σ ∈ L^∞(M, μ; ℝ)`. -/
  memLp_σ : MemLp σ ∞ μ
  /-- Strict positivity of `σ` `μ`-almost everywhere. -/
  ae_pos_σ : ∀ᵐ x ∂μ, 0 < σ x
  /-- Singular value factorization `T = W [σ] V*`. -/
  factorization :
    T = W.toContinuousLinearMap ∘L
      l2BoundedMult μ (fun x ↦ (σ x : 𝕜)) (memLp_ofReal memLp_σ) ∘L
      (V.symm : F →L[𝕜] Lp 𝕜 2 μ)
  /-- Range identification `\mathrm{ran}\,W = \overline{\mathrm{ran}\,T}`. -/
  range_W : W.range = T.range.topologicalClosure

namespace SingularValueExpansion

attribute [instance] topSpace secondCountable measSpace borelSpace sigmaFinite

variable {T : F →L[𝕜] G}

/-- Bounded multiplication operator `[σ]` on `Lp 𝕜 2 E.μ` associated with a singular value
expansion `E`. -/
def multOp (E : SingularValueExpansion T) : Lp 𝕜 2 E.μ →L[𝕜] Lp 𝕜 2 E.μ :=
  l2BoundedMult E.μ (fun x ↦ (E.σ x : 𝕜)) (memLp_ofReal E.memLp_σ)

/-- Definitional formula for `E.multOp`. -/
theorem multOp_def (E : SingularValueExpansion T) :
    E.multOp = l2BoundedMult E.μ (fun x ↦ (E.σ x : 𝕜)) (memLp_ofReal E.memLp_σ) :=
  rfl

/-- Almost-everywhere pointwise action of `E.multOp`. -/
theorem multOp_apply_ae (E : SingularValueExpansion T) (u : Lp 𝕜 2 E.μ) :
    ∀ᵐ x ∂E.μ, E.multOp u x = (E.σ x : 𝕜) * u x :=
  l2BoundedMult_apply_ae E.μ (fun x ↦ (E.σ x : 𝕜)) (memLp_ofReal E.memLp_σ) u

/-- Factorization `T = W ∘L [σ] ∘L V*` written in terms of `E.multOp`. -/
theorem factorization_multOp (E : SingularValueExpansion T) :
    T = E.W.toContinuousLinearMap ∘L E.multOp ∘L (E.V.symm : F →L[𝕜] Lp 𝕜 2 E.μ) :=
  E.factorization

/-- Pointwise factorization `T f = W ([σ] (V* f))` for `f : F`. -/
theorem apply_eq (E : SingularValueExpansion T) (f : F) :
    T f = E.W (E.multOp (E.V.symm f)) :=
  DFunLike.congr_fun E.factorization f

/-- Commutative diagram identity `T ∘L V = W ∘L [σ]`. -/
theorem comp_V (E : SingularValueExpansion T) :
    T ∘L (E.V : Lp 𝕜 2 E.μ →L[𝕜] F) = E.W.toContinuousLinearMap ∘L E.multOp := by
  ext f
  simp [E.apply_eq]

/-- Pointwise commutative diagram identity `T (V u) = W ([σ] u)`. -/
@[simp]
theorem apply_V (E : SingularValueExpansion T) (u : Lp 𝕜 2 E.μ) :
    T (E.V u) = E.W (E.multOp u) :=
  DFunLike.congr_fun E.comp_V u

/-- Strict a.e. positivity of `E.σ` makes `E.multOp` injective on `Lp 𝕜 2 E.μ`. -/
theorem injective_multOp (E : SingularValueExpansion T) :
    Function.Injective E.multOp := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  apply Lp.ext
  filter_upwards [E.multOp_apply_ae u, Lp.coeFn_zero 𝕜 2 E.μ, E.ae_pos_σ] with x hmul hzero hpos
  have h0 : (E.σ x : 𝕜) * u x = 0 := by rw [← hmul, hu, hzero, Pi.zero_apply]
  have hne : (E.σ x : 𝕜) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [(mul_eq_zero.mp h0).resolve_left hne, hzero, Pi.zero_apply]

/-- Any operator admitting a singular value expansion with `σ > 0` `μ`-a.e. is injective. -/
theorem injective_T (E : SingularValueExpansion T) :
    Function.Injective T := fun f₁ f₂ hf ↦ by
  rw [E.apply_eq, E.apply_eq] at hf
  exact E.V.symm.injective (E.injective_multOp (E.W.injective hf))

/-- Essential boundedness of the squared singular-value multiplier `x ↦ (σ(x)² : 𝕜)`. -/
theorem memLp_σ_sq (E : SingularValueExpansion T) :
    MemLp (fun x ↦ ((E.σ x ^ 2 : ℝ) : 𝕜)) ∞ E.μ := by
  have hsq : (fun x ↦ ((E.σ x ^ 2 : ℝ) : 𝕜)) = fun x ↦ (((E.σ * E.σ) x : ℝ) : 𝕜) := by
    ext x
    simp [sq]
  rw [hsq]
  exact memLp_ofReal (E.memLp_σ.mul E.memLp_σ)

/-- Measurability (hence `AEMeasurable`) of the reciprocal symbol `x ↦ ((E.σ x : 𝕜))⁻¹`. -/
theorem aemeasurable_inv_σ (E : SingularValueExpansion T) :
    AEMeasurable (fun x ↦ (E.σ x : 𝕜)⁻¹) E.μ :=
  ((RCLike.continuous_ofReal.measurable.comp E.measurable_σ).inv).aemeasurable

section CompleteCodomain

variable [CompleteSpace G]

/-- Left-inverse identity `W* ∘L W = id` for the linear isometry `W`. -/
theorem W_adjoint_comp_W (E : SingularValueExpansion T) :
    E.W.toContinuousLinearMap.adjoint ∘L E.W.toContinuousLinearMap =
      ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 E.μ) :=
  E.W.adjoint_comp_self

/-- Pointwise left-inverse identity `W* (W u) = u`. -/
theorem W_adjoint_apply_W (E : SingularValueExpansion T) (u : Lp 𝕜 2 E.μ) :
    E.W.toContinuousLinearMap.adjoint (E.W u) = u :=
  DFunLike.congr_fun E.W_adjoint_comp_W u

/-- Composition `W ∘L W*` equals the orthogonal projection onto `\overline{\mathrm{ran}\,T}`. -/
theorem W_comp_W_adjoint (E : SingularValueExpansion T) :
    E.W.toContinuousLinearMap ∘L E.W.toContinuousLinearMap.adjoint =
      T.range.topologicalClosure.starProjection := by
  ext g
  let y : G := T.range.topologicalClosure.starProjection g
  let z : G := g - y
  have hyW : y ∈ E.W.range := by
    rw [E.range_W]
    exact T.range.topologicalClosure.starProjection_apply_mem g
  obtain ⟨u, hu⟩ := hyW
  have hu' : E.W u = y := hu
  have hz_ker : E.W.toContinuousLinearMap.adjoint z = 0 := by
    have hzW : z ∈ E.W.toContinuousLinearMap.rangeᗮ := by
      change z ∈ E.W.rangeᗮ
      rw [E.range_W]
      exact T.range.topologicalClosure.sub_starProjection_mem_orthogonal g
    rw [E.W.toContinuousLinearMap.orthogonal_range, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe] at hzW
    exact hzW
  have hsplit : g = E.W u + z := by dsimp only [z]; rw [hu']; abel
  calc (E.W.toContinuousLinearMap ∘L E.W.toContinuousLinearMap.adjoint) g
      = E.W (E.W.toContinuousLinearMap.adjoint (E.W u + z)) := by rw [← hsplit]; rfl
    _ = E.W (u + 0) := by rw [map_add, E.W_adjoint_apply_W, hz_ker]
    _ = y := by rw [add_zero, hu']

/-- Pointwise projection identity `W (W* g) = P_{\overline{\mathrm{ran}\,T}} g`. -/
theorem W_apply_W_adjoint (E : SingularValueExpansion T) (g : G) :
    E.W (E.W.toContinuousLinearMap.adjoint g) = T.range.topologicalClosure.starProjection g :=
  DFunLike.congr_fun E.W_comp_W_adjoint g

/-- Contraction bound `‖W* g‖ ≤ ‖g‖` for every `g : G`. -/
theorem norm_W_adjoint_le (E : SingularValueExpansion T) (g : G) :
    ‖E.W.toContinuousLinearMap.adjoint g‖ ≤ ‖g‖ := by
  rw [← E.W.norm_map, E.W_apply_W_adjoint]
  exact T.range.topologicalClosure.norm_starProjection_apply_le g

end CompleteCodomain

section CompleteHilbert

variable [CompleteSpace F] [CompleteSpace G]

/-- Kernel-range identity `\mathrm{ker}\,T* = (\mathrm{ran}\,W)ᗮ`. -/
theorem ker_adjoint_eq (E : SingularValueExpansion T) :
    T.adjoint.ker = E.W.rangeᗮ := by
  rw [← T.orthogonal_range, E.range_W, topologicalClosure_range_orthogonal_eq]

/-- Kernel identification `\mathrm{ker}\,T* = \mathrm{ker}\,W*`. -/
theorem ker_adjoint_eq_ker_W_adjoint (E : SingularValueExpansion T) :
    T.adjoint.ker = E.W.toContinuousLinearMap.adjoint.ker := by
  rw [E.ker_adjoint_eq, ← E.W.toContinuousLinearMap.orthogonal_range]
  rfl

/-- Adjoint factorization `T* = V ∘L [σ] ∘L W*`. -/
theorem adjoint_eq (E : SingularValueExpansion T) :
    T.adjoint = (E.V : Lp 𝕜 2 E.μ →L[𝕜] F) ∘L E.multOp ∘L E.W.toContinuousLinearMap.adjoint := by
  conv_lhs => rw [E.factorization_multOp]
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm,
    multOp, l2BoundedMult_ofReal_adjoint, ← multOp_def, ContinuousLinearMap.comp_assoc]

/-- Normal-operator factorization `T* ∘L T = V ∘L [σ²] ∘L V*`. -/
theorem adjoint_comp_self_eq (E : SingularValueExpansion T)
    (hσ2 : MemLp (fun x ↦ ((E.σ x ^ 2 : ℝ) : 𝕜)) ∞ E.μ := E.memLp_σ_sq) :
    T.adjoint ∘L T =
      (E.V : Lp 𝕜 2 E.μ →L[𝕜] F) ∘L
        l2BoundedMult E.μ (fun x ↦ ((E.σ x ^ 2 : ℝ) : 𝕜)) hσ2 ∘L
        (E.V.symm : F →L[𝕜] Lp 𝕜 2 E.μ) := by
  ext f
  have hadj : T.adjoint (T f) = E.V (E.multOp (E.W.toContinuousLinearMap.adjoint (T f))) :=
    DFunLike.congr_fun E.adjoint_eq (T f)
  rw [ContinuousLinearMap.comp_apply, hadj, E.apply_eq, E.W_adjoint_apply_W]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  congr 1
  have hmul : ((fun x ↦ (E.σ x : 𝕜)) * fun x ↦ (E.σ x : 𝕜)) =
      fun x ↦ ((E.σ x ^ 2 : ℝ) : 𝕜) := by
    ext x; push_cast; exact (sq _).symm
  have hcomp : E.multOp ∘L E.multOp =
      l2BoundedMult E.μ (fun x ↦ ((E.σ x ^ 2 : ℝ) : 𝕜)) hσ2 := by
    rw [multOp_def, l2BoundedMult_comp E.μ (memLp_ofReal E.memLp_σ)
      (memLp_ofReal E.memLp_σ) (hmul ▸ hσ2)]
    exact l2BoundedMult_congr_ae E.μ _ _ (Eventually.of_forall fun x ↦ by simp [sq])
  exact DFunLike.congr_fun hcomp (E.V.symm f)

/-- Almost-everywhere spectral formula `(V* (T† g))(x) = (σ(x) : 𝕜)⁻¹ * (W* g)(x)` for
`g ∈ D(T†)`. -/
theorem symm_V_unboundedMoorePenrose_ae (E : SingularValueExpansion T) {g : G}
    (hg : g ∈ unboundedMoorePenroseDomain T) :
    ∀ᵐ x ∂E.μ,
      (E.V.symm (unboundedMoorePenrose T ⟨g, hg⟩)) x =
        (E.σ x : 𝕜)⁻¹ * (E.W.toContinuousLinearMap.adjoint g) x := by
  let f : F := unboundedMoorePenrose T ⟨g, hg⟩
  have hTf : E.W (E.multOp (E.V.symm f)) = E.W (E.W.toContinuousLinearMap.adjoint g) := by
    calc E.W (E.multOp (E.V.symm f)) = T f := (E.apply_eq f).symm
      _ = T.range.topologicalClosure.starProjection g := apply_unboundedMoorePenrose T ⟨g, hg⟩
      _ = E.W (E.W.toContinuousLinearMap.adjoint g) := (E.W_apply_W_adjoint g).symm
  have hmult : E.multOp (E.V.symm f) = E.W.toContinuousLinearMap.adjoint g := E.W.injective hTf
  filter_upwards [E.multOp_apply_ae (E.V.symm f), E.ae_pos_σ] with x hx hpos
  have hwx : (E.σ x : 𝕜) * (E.V.symm f) x = (E.W.toContinuousLinearMap.adjoint g) x := by
    rw [← hx, hmult]
  have hne : (E.σ x : 𝕜) ≠ 0 := by exact_mod_cast hpos.ne'
  change (E.V.symm f) x = (E.σ x : 𝕜)⁻¹ * (E.W.toContinuousLinearMap.adjoint g) x
  rw [← hwx, inv_mul_cancel_left₀ hne]

/-- Domain characterization for `T† = V [σ⁻¹] W*`: a vector `g : G` belongs to
`unboundedMoorePenroseDomain T` if and only if `x ↦ (σ(x) : 𝕜)⁻¹ * (W* g)(x)` lies in
`L²(E.μ)`. -/
theorem mem_unboundedMoorePenroseDomain_iff (E : SingularValueExpansion T) (g : G) :
    g ∈ unboundedMoorePenroseDomain T ↔
      MemLp (fun x ↦ (E.σ x : 𝕜)⁻¹ * (E.W.toContinuousLinearMap.adjoint g) x) 2 E.μ := by
  let w : Lp 𝕜 2 E.μ := E.W.toContinuousLinearMap.adjoint g
  constructor
  · intro hg
    exact (Lp.memLp (E.V.symm (unboundedMoorePenrose T ⟨g, hg⟩))).ae_eq
      (E.symm_V_unboundedMoorePenrose_ae hg)
  · intro hw
    let u : Lp 𝕜 2 E.μ := hw.toLp (fun x ↦ (E.σ x : 𝕜)⁻¹ * w x)
    have hmult : E.multOp u = w := by
      apply Lp.ext
      filter_upwards [E.multOp_apply_ae u, hw.coeFn_toLp, E.ae_pos_σ] with x h1 h2 hpos
      have hne : (E.σ x : 𝕜) ≠ 0 := by exact_mod_cast hpos.ne'
      have h2' : u x = (E.σ x : 𝕜)⁻¹ * w x := h2
      rw [h1, h2', mul_inv_cancel_left₀ hne]
    have hproj_range : T.range.topologicalClosure.starProjection g ∈ T.range := by
      refine ⟨E.V u, ?_⟩
      change T (E.V u) = T.range.topologicalClosure.starProjection g
      rw [E.apply_V, hmult, E.W_apply_W_adjoint]
    have horth : g - T.range.topologicalClosure.starProjection g ∈ T.rangeᗮ := by
      rw [← topologicalClosure_range_orthogonal_eq]
      exact T.range.topologicalClosure.sub_starProjection_mem_orthogonal g
    rw [unboundedMoorePenroseDomain]
    simpa only [add_sub_cancel] using Submodule.add_mem_sup hproj_range horth

/-- Unbounded multiplication factorization `T† g = V ([σ⁻¹] (W* g))` for every `g ∈ D(T†)`. -/
theorem unboundedMoorePenrose_apply (E : SingularValueExpansion T) {g : G}
    (hg : g ∈ unboundedMoorePenroseDomain T) :
    unboundedMoorePenrose T ⟨g, hg⟩ =
      E.V (l2UnboundedMult E.μ (fun x ↦ (E.σ x : 𝕜)⁻¹) E.aemeasurable_inv_σ
        ⟨E.W.toContinuousLinearMap.adjoint g,
          (E.mem_unboundedMoorePenroseDomain_iff g).mp hg⟩) := by
  apply E.V.symm.injective
  rw [E.V.symm_apply_apply]
  apply Lp.ext
  filter_upwards [E.symm_V_unboundedMoorePenrose_ae hg,
    l2UnboundedMult_apply_ae E.μ (fun x ↦ (E.σ x : 𝕜)⁻¹) E.aemeasurable_inv_σ
      ⟨E.W.toContinuousLinearMap.adjoint g,
        (E.mem_unboundedMoorePenroseDomain_iff g).mp hg⟩] with x hx₁ hx₂
  exact hx₁.trans hx₂.symm

/-- **Crane–Gockenbach closed-range criterion (positive form).** The range of `T` is closed in `G`
if and only if the singular-value function `E.σ` is essentially bounded away from zero. -/
theorem isClosed_range_iff_ae_bddBelow (E : SingularValueExpansion T) :
    IsClosed (T.range : Set G) ↔ ∃ ε > 0, ∀ᵐ x ∂E.μ, ε ≤ E.σ x := by
  rw [← antilipschitz_iff_isClosed_range_of_injective T E.injective_T]
  constructor
  · rintro ⟨c, hc, hbound⟩
    refine ⟨c / 2, half_pos hc, ?_⟩
    by_contra hnot
    have hmeas_pos : 0 < E.μ {x | E.σ x < c / 2} :=
      pos_iff_ne_zero.mpr fun hzero ↦ hnot <|
        (measure_eq_zero_iff_ae_notMem.mp hzero).mono fun x hx ↦ not_lt.mp hx
    obtain ⟨B, hB_meas, hB_sub, hB_pos, hB_top⟩ :=
      Measure.exists_subset_measure_lt_top
        (measurableSet_lt E.measurable_σ measurable_const) hmeas_pos
    let u : Lp 𝕜 2 E.μ := indicatorConstLp 2 hB_meas hB_top.ne (1 : 𝕜)
    have hu_pos : 0 < ‖u‖ := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
      have hreal_pos : 0 < E.μ.real B := ENNReal.toReal_pos hB_pos.ne' hB_top.ne
      have hrpow_pos : 0 < E.μ.real B ^ (1 / (2 : ℝ≥0∞).toReal) :=
        Real.rpow_pos_of_pos hreal_pos _
      simpa using hrpow_pos
    have hmult_le : ‖E.multOp u‖ ≤ (c / 2) * ‖u‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [E.multOp_apply_ae u,
        indicatorConstLp_coeFn (p := 2) (μ := E.μ) (s := B) (hs := hB_meas)
          (hμs := hB_top.ne) (c := (1 : 𝕜)),
        E.ae_pos_σ] with x hmul hind hpos
      have hind' : u x = B.indicator (fun _ ↦ (1 : 𝕜)) x := hind
      rw [hmul, hind']
      by_cases hxB : x ∈ B
      · have hlt : E.σ x < c / 2 := hB_sub hxB
        simp [Set.indicator_of_mem hxB, abs_of_pos hpos, hlt.le]
      · simp [Set.indicator_of_notMem hxB]
    have hlow : c * ‖u‖ ≤ ‖E.multOp u‖ := by
      have hf := hbound (E.V u)
      rwa [E.V.norm_map, E.apply_V, E.W.norm_map] at hf
    nlinarith [hc, hu_pos, hlow, hmult_le]
  · rintro ⟨ε, hε, hae⟩
    refine ⟨ε, hε, fun f ↦ ?_⟩
    let u : Lp 𝕜 2 E.μ := E.V.symm f
    have hle : ‖(ε : 𝕜) • u‖ ≤ ‖E.multOp u‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Lp.coeFn_smul (ε : 𝕜) u, E.multOp_apply_ae u, hae] with x hsmul hmul hεx
      rw [hsmul, Pi.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hε,
        hmul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hε.le.trans hεx)]
      exact mul_le_mul_of_nonneg_right hεx (norm_nonneg (u x))
    calc ε * ‖f‖ = ‖(ε : 𝕜) • u‖ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hε, E.V.symm.norm_map]
      _ ≤ ‖E.multOp u‖ := hle
      _ = ‖E.W (E.multOp u)‖ := (E.W.norm_map _).symm
      _ = ‖T f‖ := (congrArg norm (E.apply_eq f)).symm

/-- **Crane–Gockenbach ill-posedness criterion.** The range of `T` is not closed in `G` if and
only if `E.σ` is not essentially bounded away from zero. -/
theorem not_isClosed_range_iff_not_ae_bddBelow (E : SingularValueExpansion T) :
    ¬ IsClosed (T.range : Set G) ↔ ¬ ∃ ε > 0, ∀ᵐ x ∂E.μ, ε ≤ E.σ x :=
  not_congr E.isClosed_range_iff_ae_bddBelow

/-- On a nontrivial Hilbert domain `F`, `minModulus T = 0` if and only if `E.σ` is not essentially
bounded away from zero. -/
theorem minModulus_eq_zero_iff_not_ae_bddBelow [Nontrivial F] (E : SingularValueExpansion T) :
    minModulus T = 0 ↔ ¬ ∃ ε > 0, ∀ᵐ x ∂E.μ, ε ≤ E.σ x :=
  (minModulus_eq_zero_iff_not_isClosed_range T E.injective_T).trans
    E.not_isClosed_range_iff_not_ae_bddBelow

end CompleteHilbert

end SingularValueExpansion

end SingularValueExpansionDef

namespace SingularValueExpansion

/-- Canonical singular value expansion of a strictly positive real bounded multiplication operator
`l2BoundedMult μ (fun x ↦ (σ x : 𝕜)) hσ'` on `Lp 𝕜 2 μ` over any second-countable `σ`-finite Borel
measure space `(M₀, μ)`. -/
def ofBoundedMult {𝕜 : Type*} [RCLike 𝕜] {M₀ : Type} [TopologicalSpace M₀]
    [SecondCountableTopology M₀] [MeasurableSpace M₀] [BorelSpace M₀]
    (μ : Measure M₀) [SigmaFinite μ] {σ : M₀ → ℝ} (hmeas : Measurable σ)
    (hσ : MemLp σ ∞ μ) (hpos : ∀ᵐ x ∂μ, 0 < σ x)
    (hσ' : MemLp (fun x ↦ (σ x : 𝕜)) ∞ μ := memLp_ofReal hσ) :
    SingularValueExpansion (l2BoundedMult μ (fun x ↦ (σ x : 𝕜)) hσ') where
  M := M₀
  μ := μ
  V := LinearIsometryEquiv.refl 𝕜 (Lp 𝕜 2 μ)
  W := LinearIsometry.id
  σ := σ
  measurable_σ := hmeas
  memLp_σ := hσ
  ae_pos_σ := hpos
  factorization := by
    ext1 u
    simp [l2BoundedMult_congr_ae μ hσ' (memLp_ofReal hσ) (Eventually.of_forall fun _ ↦ rfl)]
  range_W := by
    symm
    change (l2BoundedMult μ (fun x ↦ (σ x : 𝕜)) hσ').range.topologicalClosure =
      LinearMap.range LinearMap.id
    rw [LinearMap.range_id, Submodule.topologicalClosure_eq_top_iff,
      ContinuousLinearMap.orthogonal_range, l2BoundedMult_ofReal_adjoint, LinearMap.ker_eq_bot,
      injective_iff_map_eq_zero]
    intro u hu
    rw [ContinuousLinearMap.coe_coe] at hu
    apply Lp.ext
    filter_upwards [l2BoundedMult_apply_ae μ _ hσ' u, Lp.coeFn_zero 𝕜 2 μ, hpos] with x hm hz hp
    have h0 : (σ x : 𝕜) * u x = 0 := by rw [← hm, hu, hz, Pi.zero_apply]
    have hne : (σ x : 𝕜) ≠ 0 := by exact_mod_cast hp.ne'
    rw [(mul_eq_zero.mp h0).resolve_left hne, hz, Pi.zero_apply]

end SingularValueExpansion

end Papers.arxiv_2602_09505
