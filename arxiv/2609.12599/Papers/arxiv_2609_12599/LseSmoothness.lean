module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zebin Chen, Fei Xing, Yang Chen, Hua Liu,
   Andy HF Chow, Yuhua Qian, Yu Zhang, "SIMS: Scale-Invariant Merit-Function-Based Scalarization
   for Multi-Task Learning", arXiv:2609.12599 (v1), https://arxiv.org/abs/2609.12599, DOI:
   https://doi.org/10.1145/3770855.3818042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Log-Sum-Exp Weak Convexity, Smoothness, and Saddle-Point Surrogate Structure

Formalization under standard Lean axioms of the regularity assumptions, log-sum-exp weak
convexity preservation, strongly convex inner surrogate structure, log-sum-exp gradient
Lipschitzness, and saddle-function partial gradient smoothness for scale-invariant
merit-function-based scalarization.

## Main declarations

* `Papers.arxiv_2609_12599.IsMuWeaklyConvex`, `Papers.arxiv_2609_12599.IsEllLipschitz`,
  `Papers.arxiv_2609_12599.IsZetaSmooth`: standing weak convexity, Lipschitz continuity, and
  gradient Lipschitz smoothness predicates on a real inner product space, together with algebraic
  closure properties and the Lipschitz gradient norm bound `IsEllLipschitz.norm_grad_le`.
* `Papers.arxiv_2609_12599.convexOn_log_sum_exp`, `Papers.arxiv_2609_12599.maxParam`,
  `Papers.arxiv_2609_12599.isMuWeaklyConvex_log_sum_exp`,
  `Papers.arxiv_2609_12599.isMuWeaklyConvex_tau_log_sum_exp`: convexity and `max_i μ_i`-weak
  convexity preservation under log-sum-exp aggregation.
* `Papers.arxiv_2609_12599.uLambdaTerm`, `Papers.arxiv_2609_12599.uLambda`,
  `Papers.arxiv_2609_12599.hLambdaTau`, `Papers.arxiv_2609_12599.vLambdaTau`,
  `Papers.arxiv_2609_12599.iInf_vLambdaTau_eq_neg_iSup_iInf`: regularized merit function
  `u_λ`, log-sum-exp saddle surrogate `h_{λ,τ}`, outer objective `v_{λ,τ}`, and the min-max
  saddle-point identity.
* `Papers.arxiv_2609_12599.strongConvexOn_hLambdaTau_thetaPrime`,
  `Papers.arxiv_2609_12599.strictConvexOn_hLambdaTau_thetaPrime`,
  `Papers.arxiv_2609_12599.existsUnique_isMinOn_hLambdaTau`,
  `Papers.arxiv_2609_12599.existsUnique_isMinOn_hLambdaTau_of_finiteDimensional`,
  `Papers.arxiv_2609_12599.thetaStar`,
  `Papers.arxiv_2609_12599.vLambdaTau_eq_neg_hLambdaTau_thetaStar`: `(λ - max_i μ_i)`-strong
  convexity, strict convexity, existence and uniqueness of the inner minimizer `θ^*_{λ,τ}(θ)`,
  and evaluation of `v_{λ,τ}(θ)` at `θ^*_{λ,τ}(θ)`.
* `Papers.arxiv_2609_12599.lseWeight`, `Papers.arxiv_2609_12599.gMu`,
  `Papers.arxiv_2609_12599.gMuGrad`, `Papers.arxiv_2609_12599.hasFDerivAt_gMu`,
  `Papers.arxiv_2609_12599.lem_lse_smoothness`: softmax aggregation weights, Fréchet derivative
  of `g_μ`, and `(max_i ℓ_i^2 / μ + max_i ζ_i)`-smoothness of log-sum-exp smoothing.
* `Papers.arxiv_2609_12599.aggWeight`, `Papers.arxiv_2609_12599.gradThetaPrimeH`,
  `Papers.arxiv_2609_12599.gradThetaH`, `Papers.arxiv_2609_12599.smoothnessParamH`,
  `Papers.arxiv_2609_12599.isZetaSmooth_hLambdaTau_thetaPrime`,
  `Papers.arxiv_2609_12599.isZetaSmooth_hLambdaTau_theta`,
  `Papers.arxiv_2609_12599.norm_gradThetaPrimeH_sub_left_le`,
  `Papers.arxiv_2609_12599.norm_gradThetaH_sub_right_le`,
  `Papers.arxiv_2609_12599.gradThetaPrimeH_thetaStar_eq_zero`: partial gradients of `h_{λ,τ}`,
  their `(max_i ℓ_i^2 / τ + max_i ζ_i + λ)`-Lipschitz smoothness and cross-Lipschitz bounds, and
  first-order stationarity at `θ^*_{λ,τ}(θ)`.

## Source correspondence

Anchored to `SIMS.tex`:

* Assumption 1 (Section 5.3, lines 1264–1268): `IsMuWeaklyConvex`.
* Assumption 2 (Section 5.4, lines 1385–1391): `IsEllLipschitz`,
  `isEllLipschitz_iff_lipschitzWith`, `IsEllLipschitz.norm_grad_le`.
* Assumption 3 (Section 5.4, lines 1394–1398): `IsZetaSmooth`.
* Equations (4)–(5) (Section 5.3, lines 1209–1222) and Equation (8)
  (Appendix A.3, lines 1931–1944): `uLambdaTerm`, `uLambda`, `hLambdaTau`, `vLambdaTau`,
  `iInf_vLambdaTau_eq_neg_iSup_iInf`.
* Lemma 5.6 (Section 5.3, lines 1270–1277, 2242–2250):
  `strongConvexOn_hLambdaTau_thetaPrime`, `strictConvexOn_hLambdaTau_thetaPrime`,
  `existsUnique_isMinOn_hLambdaTau`, `existsUnique_isMinOn_hLambdaTau_of_finiteDimensional`,
  `thetaStar`, `isMinOn_thetaStar`, `thetaStar_unique`, `vLambdaTau_eq_neg_hLambdaTau_thetaStar`.
* Equations (6)–(7) (Section 5.4, lines 1337–1359): `aggWeight`,
  `gradThetaPrimeH`, `gradThetaH`, `hasFDerivAt_hLambdaTau_thetaPrime`,
  `hasFDerivAt_hLambdaTau_theta`.
* Lemma 5.8 (Section 5.4, lines 1401–1403, 2426–2428): block-wise `smoothnessParamH`,
  `isZetaSmooth_hLambdaTau_thetaPrime`, `isZetaSmooth_hLambdaTau_theta`,
  `norm_gradThetaPrimeH_sub_left_le`, `norm_gradThetaH_sub_right_le`,
  `gradThetaPrimeH_thetaStar_eq_zero` (see `Papers.arxiv_2609_12599.JointSmoothness` for the
  joint Euclidean product smoothness analysis and counterexamples to the literal joint constant).
* Lemma A.2 (Appendix A.3, lines 1983–2022): `convexOn_log_sum_exp`,
  `isMuWeaklyConvex_log_sum_exp`, `isMuWeaklyConvex_tau_log_sum_exp`.
* Lemma A.3 (Appendix A.3, lines 2135–2208): `lseWeight`, `gMu`, `gMuGrad`,
  `hasFDerivAt_gMu`, `lem_lse_smoothness`.

## Formalization notes

See `Papers.arxiv_2609_12599.JointSmoothness` and `README.md#formalization-notes` regarding
the block-wise vs. joint smoothness constant in Lemma 5.8 (`SIMS.tex:1401-1403, 2426-2428`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2609_12599

/-! ### Standing regularity assumptions: weak convexity, Lipschitzness, and smoothness -/

section Assumptions

section WeakConvexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global `μ`-weak convexity of `f : E → ℝ` with modulus `μ ∈ ℝ`: the quadratically shifted
function `θ ↦ f θ + (μ / 2) * ‖θ‖ ^ 2` is convex on `Set.univ`. -/
def IsMuWeaklyConvex (μ : ℝ) (f : E → ℝ) : Prop :=
  ConvexOn ℝ Set.univ (fun θ : E ↦ f θ + (μ / 2) * ‖θ‖ ^ 2)
/-- Definitional equality for `IsMuWeaklyConvex`. -/
theorem isMuWeaklyConvex_def (μ : ℝ) (f : E → ℝ) :
    IsMuWeaklyConvex μ f = ConvexOn ℝ Set.univ (fun θ : E ↦ f θ + (μ / 2) * ‖θ‖ ^ 2) := rfl
/-- Characterization of `IsMuWeaklyConvex` as convexity of `θ ↦ f θ + (μ / 2) * ‖θ‖ ^ 2` on
`Set.univ`. -/
@[simp, grind =] theorem isMuWeaklyConvex_iff {μ : ℝ} {f : E → ℝ} :
    IsMuWeaklyConvex μ f ↔ ConvexOn ℝ Set.univ (fun θ : E ↦ f θ + (μ / 2) * ‖θ‖ ^ 2) := Iff.rfl

/-- `IsMuWeaklyConvex μ f` is equivalent to `StrongConvexOn Set.univ (-μ) f`. -/
theorem isMuWeaklyConvex_iff_strongConvexOn {μ : ℝ} {f : E → ℝ} :
    IsMuWeaklyConvex μ f ↔ StrongConvexOn Set.univ (-μ) f := by
  rw [isMuWeaklyConvex_iff, strongConvexOn_iff_convex]; simp only [neg_div, neg_mul, sub_neg_eq_add]

/-- Every convex function on `Set.univ` is `0`-weakly convex. -/
theorem isMuWeaklyConvex_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    IsMuWeaklyConvex 0 f := by simpa [IsMuWeaklyConvex] using hf

/-- Monotonicity of `IsMuWeaklyConvex` in the weak-convexity modulus `μ₁ ≤ μ₂`. -/
theorem IsMuWeaklyConvex.mono {μ₁ μ₂ : ℝ} {f : E → ℝ} (h : IsMuWeaklyConvex μ₁ f)
    (hμ : μ₁ ≤ μ₂) : IsMuWeaklyConvex μ₂ f :=
  isMuWeaklyConvex_iff_strongConvexOn.2
    ((isMuWeaklyConvex_iff_strongConvexOn.1 h).mono (neg_le_neg hμ))

private lemma convexOn_univ_affine_inner (a : ℝ) (z : E) (b : ℝ) :
    ConvexOn ℝ Set.univ (fun θ : E ↦ a * ⟪θ, z⟫ + b) :=
  ⟨convex_univ, fun _ _ _ _ s t _ _ hst ↦ by
    simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
    linarith [show b = s * b + t * b by rw [← add_mul, hst, one_mul]]⟩

/-- Shifted-center characterization of `IsMuWeaklyConvex`: for any center `z : E`, `f` is
`μ`-weakly convex if and only if `θ ↦ f θ + (μ / 2) * ‖θ - z‖ ^ 2` is convex on `Set.univ`. -/
theorem isMuWeaklyConvex_iff_convexOn_add_norm_sub_sq {μ : ℝ} {f : E → ℝ} (z : E) :
    IsMuWeaklyConvex μ f ↔ ConvexOn ℝ Set.univ (fun θ : E ↦ f θ + (μ / 2) * ‖θ - z‖ ^ 2) := by
  rw [isMuWeaklyConvex_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (h.add (convexOn_univ_affine_inner (-μ) z ((μ / 2) * ‖z‖ ^ 2))).congr fun _ _ ↦ by
      simp only [Pi.add_apply, norm_sub_sq_real]; ring
  · exact (h.add (convexOn_univ_affine_inner μ z (-((μ / 2) * ‖z‖ ^ 2)))).congr fun _ _ ↦ by
      simp only [Pi.add_apply, norm_sub_sq_real]; ring

/-- Nonnegative scalar multiplication scales the weak-convexity modulus by `c`. -/
theorem IsMuWeaklyConvex.const_mul {μ c : ℝ} {f : E → ℝ} (h : IsMuWeaklyConvex μ f)
    (hc : 0 ≤ c) : IsMuWeaklyConvex (c * μ) (fun θ : E ↦ c * f θ) :=
  (h.smul hc).congr fun _ _ ↦ by simp only [smul_eq_mul]; ring

/-- Division by a positive scalar `0 < c` divides the weak-convexity modulus by `c`. -/
theorem IsMuWeaklyConvex.div_const {μ c : ℝ} {f : E → ℝ} (h : IsMuWeaklyConvex μ f)
    (hc : 0 < c) : IsMuWeaklyConvex (μ / c) (fun θ : E ↦ f θ / c) := by
  simpa only [div_eq_inv_mul] using h.const_mul (inv_nonneg.2 hc.le)

/-- Subtracting a constant preserves `IsMuWeaklyConvex` with the same modulus. -/
theorem IsMuWeaklyConvex.sub_const {μ : ℝ} {f : E → ℝ} (h : IsMuWeaklyConvex μ f) (c : ℝ) :
    IsMuWeaklyConvex μ (fun θ : E ↦ f θ - c) :=
  (h.add (convexOn_const (-c) convex_univ)).congr fun _ _ ↦ by simp only [Pi.add_apply]; ring

/-- Adding a constant preserves `IsMuWeaklyConvex` with the same modulus. -/
theorem IsMuWeaklyConvex.add_const {μ : ℝ} {f : E → ℝ} (h : IsMuWeaklyConvex μ f) (c : ℝ) :
    IsMuWeaklyConvex μ (fun θ : E ↦ f θ + c) :=
  (h.add (convexOn_const c convex_univ)).congr fun _ _ ↦ by simp only [Pi.add_apply]; ring

/-- `μ`-weak convexity of `f : E → ℝ` on a set `s : Set E` with nonnegative modulus `0 ≤ μ`:
the quadratically shifted function `θ ↦ f θ + (μ / 2) * ‖θ‖ ^ 2` is convex on `s`. -/
def IsWeaklyConvexOn (μ : ℝ) (f : E → ℝ) (s : Set E) : Prop :=
  0 ≤ μ ∧ ConvexOn ℝ s (fun θ : E ↦ f θ + (μ / 2) * ‖θ‖ ^ 2)

/-- Equivalence between `IsWeaklyConvexOn μ f Set.univ` and
`0 ≤ μ ∧ IsMuWeaklyConvex μ f`. -/
theorem isWeaklyConvexOn_univ_iff_isMuWeaklyConvex {μ : ℝ} {f : E → ℝ} :
    IsWeaklyConvexOn μ f Set.univ ↔ 0 ≤ μ ∧ IsMuWeaklyConvex μ f := Iff.rfl

/-- Bridge from `IsMuWeaklyConvex` with `0 ≤ μ` to `IsWeaklyConvexOn` on `Set.univ`. -/
theorem IsMuWeaklyConvex.isWeaklyConvexOn {μ : ℝ} {f : E → ℝ} (h : IsMuWeaklyConvex μ f)
    (hμ : 0 ≤ μ) : IsWeaklyConvexOn μ f Set.univ := ⟨hμ, h⟩

/-- On a finite-dimensional real inner product space (such as $\mathbb{R}^d$), every globally
`μ`-weakly convex function is automatically continuous. -/
theorem IsMuWeaklyConvex.continuous [FiniteDimensional ℝ E] {μ : ℝ} {f : E → ℝ}
    (h : IsMuWeaklyConvex μ f) : Continuous f := by
  have hconv : Continuous (fun θ : E ↦ f θ + (μ / 2) * ‖θ‖ ^ 2) :=
    continuousOn_univ.1 (h.continuousOn isOpen_univ)
  have hquad : Continuous (fun θ : E ↦ (μ / 2) * ‖θ‖ ^ 2) := by fun_prop
  have hsub : Continuous (fun θ : E ↦ (f θ + (μ / 2) * ‖θ‖ ^ 2) - (μ / 2) * ‖θ‖ ^ 2) :=
    hconv.sub hquad
  simpa only [add_sub_cancel_right] using hsub

end WeakConvexity

section Lipschitz
variable {E : Type*} [NormedAddCommGroup E]

/-- Global `ℓ`-Lipschitz continuity of `f : E → ℝ`: `0 ≤ ℓ` and
`|f θ₁ - f θ₂| ≤ ℓ * ‖θ₁ - θ₂‖` for all `θ₁, θ₂ : E`. -/
def IsEllLipschitz (ℓ : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ ℓ ∧ ∀ θ₁ θ₂ : E, |f θ₁ - f θ₂| ≤ ℓ * ‖θ₁ - θ₂‖
/-- Definitional equality for `IsEllLipschitz`. -/
theorem isEllLipschitz_def (ℓ : ℝ) (f : E → ℝ) :
    IsEllLipschitz ℓ f = (0 ≤ ℓ ∧ ∀ θ₁ θ₂ : E, |f θ₁ - f θ₂| ≤ ℓ * ‖θ₁ - θ₂‖) := rfl
/-- Characterization of `IsEllLipschitz`. -/
@[simp, grind =] theorem isEllLipschitz_iff {ℓ : ℝ} {f : E → ℝ} :
    IsEllLipschitz ℓ f ↔ 0 ≤ ℓ ∧ ∀ θ₁ θ₂ : E, |f θ₁ - f θ₂| ≤ ℓ * ‖θ₁ - θ₂‖ := Iff.rfl

/-- Bridge between `IsEllLipschitz ℓ f` and Mathlib's `LipschitzWith (Real.toNNReal ℓ) f`. -/
theorem isEllLipschitz_iff_lipschitzWith {ℓ : ℝ} {f : E → ℝ} :
    IsEllLipschitz ℓ f ↔ 0 ≤ ℓ ∧ LipschitzWith (Real.toNNReal ℓ) f := by
  refine ⟨fun ⟨hℓ, h⟩ ↦ ⟨hℓ, LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_⟩,
    fun ⟨hℓ, h⟩ ↦ ⟨hℓ, fun θ₁ θ₂ ↦ ?_⟩⟩
  · simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal ℓ hℓ] using h θ₁ θ₂
  · simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal ℓ hℓ] using h.dist_le_mul θ₁ θ₂

namespace IsEllLipschitz

/-- The Lipschitz constant `ℓ` is nonnegative. -/
theorem nonneg {ℓ : ℝ} {f : E → ℝ} (h : IsEllLipschitz ℓ f) : 0 ≤ ℓ := h.1
/-- Pairwise distance bound `|f θ₁ - f θ₂| ≤ ℓ * ‖θ₁ - θ₂‖`. -/
theorem abs_sub_le {ℓ : ℝ} {f : E → ℝ} (h : IsEllLipschitz ℓ f) (θ₁ θ₂ : E) :
    |f θ₁ - f θ₂| ≤ ℓ * ‖θ₁ - θ₂‖ := h.2 θ₁ θ₂

/-- Monotonicity of `IsEllLipschitz` in the Lipschitz constant `ℓ₁ ≤ ℓ₂`. -/
theorem mono {ℓ₁ ℓ₂ : ℝ} {f : E → ℝ} (h : IsEllLipschitz ℓ₁ f) (hℓ : ℓ₁ ≤ ℓ₂) :
    IsEllLipschitz ℓ₂ f :=
  ⟨h.nonneg.trans hℓ, fun θ₁ θ₂ ↦
    (h.abs_sub_le θ₁ θ₂).trans (mul_le_mul_of_nonneg_right hℓ (norm_nonneg _))⟩

/-- Every `ℓ`-Lipschitz function is globally continuous. -/
theorem continuous {ℓ : ℝ} {f : E → ℝ} (h : IsEllLipschitz ℓ f) : Continuous f :=
  (isEllLipschitz_iff_lipschitzWith.1 h).2.continuous

/-- Negating an `ℓ`-Lipschitz function preserves `ℓ`-Lipschitzness. -/
theorem neg {ℓ : ℝ} {f : E → ℝ} (h : IsEllLipschitz ℓ f) :
    IsEllLipschitz ℓ (fun θ : E ↦ -f θ) :=
  ⟨h.nonneg, fun θ₁ θ₂ ↦ by
    change |-f θ₁ - -f θ₂| ≤ ℓ * ‖θ₁ - θ₂‖; rw [neg_sub_neg, abs_sub_comm]
    exact h.abs_sub_le θ₁ θ₂⟩

/-- Subtracting a constant preserves `IsEllLipschitz`. -/
theorem sub_const {ℓ : ℝ} {f : E → ℝ} (h : IsEllLipschitz ℓ f) (c : ℝ) :
    IsEllLipschitz ℓ (fun θ : E ↦ f θ - c) :=
  ⟨h.nonneg, fun θ₁ θ₂ ↦ by
    change |(f θ₁ - c) - (f θ₂ - c)| ≤ ℓ * ‖θ₁ - θ₂‖; rw [sub_sub_sub_cancel_right]
    exact h.abs_sub_le θ₁ θ₂⟩

/-- Subtracting an `ℓ`-Lipschitz function from a constant preserves `IsEllLipschitz`. -/
theorem const_sub {ℓ : ℝ} {f : E → ℝ} (h : IsEllLipschitz ℓ f) (c : ℝ) :
    IsEllLipschitz ℓ (fun θ : E ↦ c - f θ) :=
  ⟨h.nonneg, fun θ₁ θ₂ ↦ by
    change |(c - f θ₁) - (c - f θ₂)| ≤ ℓ * ‖θ₁ - θ₂‖; rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact h.abs_sub_le θ₁ θ₂⟩

/-- Gradient norm bound for an `ℓ`-Lipschitz function: if `f` is `ℓ`-Lipschitz and has gradient
`g` at `θ`, then `‖g‖ ≤ ℓ`. -/
theorem norm_grad_le [InnerProductSpace ℝ E] {ℓ : ℝ} {f : E → ℝ} {g θ : E}
    (h : IsEllLipschitz ℓ f) (hd : HasFDerivAt f (innerSL ℝ g) θ) : ‖g‖ ≤ ℓ := by
  by_cases hg : g = 0
  · simp [hg, h.nonneg]
  · have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg
    set φ : ℝ → ℝ := fun t ↦ f (θ + t • g)
    have hpath : HasDerivAt (fun t : ℝ ↦ θ + t • g) g 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add θ
    have hφ : HasDerivAt φ (‖g‖ ^ 2) 0 := by
      have hd0 : HasFDerivAt f (innerSL ℝ g) (θ + (0 : ℝ) • g) := by
        simpa only [zero_smul, add_zero] using hd
      simpa [φ, Function.comp_def, real_inner_self_eq_norm_sq] using
        hd0.comp_hasDerivAt (0 : ℝ) hpath
    have htend : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 (‖g‖ ^ 2)) :=
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hφ.hasDerivWithinAt
    have hbd : ∀ᶠ t : ℝ in 𝓝[>] 0, slope φ 0 t ≤ ℓ * ‖g‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [slope_def_field, φ, sub_zero, zero_smul, add_zero]
      rw [div_le_iff₀ ht]
      have hlip := (le_abs_self _).trans (h.abs_sub_le (θ + t • g) θ)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
      linarith
    exact le_of_mul_le_mul_right (by simpa only [sq] using le_of_tendsto htend hbd) hgpos

end IsEllLipschitz
end Lipschitz

section Smoothness
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global `ζ`-smoothness of `f : E → ℝ` with gradient field `gf : E → E`, defined via
`TauCeti.HasLipschitzGrad ζ f gf`. -/
def IsZetaSmooth (ζ : ℝ) (f : E → ℝ) (gf : E → E) : Prop :=
  TauCeti.HasLipschitzGrad ζ f gf
/-- Definitional equality for `IsZetaSmooth`. -/
theorem isZetaSmooth_def (ζ : ℝ) (f : E → ℝ) (gf : E → E) :
    IsZetaSmooth ζ f gf = TauCeti.HasLipschitzGrad ζ f gf := rfl
/-- Characterization of `IsZetaSmooth`. -/
@[simp, grind =] theorem isZetaSmooth_iff {ζ : ℝ} {f : E → ℝ} {gf : E → E} :
    IsZetaSmooth ζ f gf ↔
      0 ≤ ζ ∧ (∀ θ : E, HasFDerivAt f (innerSL ℝ (gf θ)) θ) ∧
        ∀ θ₁ θ₂ : E, ‖gf θ₁ - gf θ₂‖ ≤ ζ * ‖θ₁ - θ₂‖ := Iff.rfl
/-- Equivalence between `IsZetaSmooth` and `TauCeti.HasLipschitzGrad`. -/
theorem isZetaSmooth_iff_hasLipschitzGrad {ζ : ℝ} {f : E → ℝ} {gf : E → E} :
    IsZetaSmooth ζ f gf ↔ TauCeti.HasLipschitzGrad ζ f gf := Iff.rfl

namespace IsZetaSmooth

/-- The smoothness parameter `ζ` is nonnegative. -/
theorem nonneg {ζ : ℝ} {f : E → ℝ} {gf : E → E} (h : IsZetaSmooth ζ f gf) : 0 ≤ ζ := h.1
/-- At every point `θ : E`, `f` has Fréchet derivative `innerSL ℝ (gf θ)`. -/
theorem hasFDerivAt {ζ : ℝ} {f : E → ℝ} {gf : E → E} (h : IsZetaSmooth ζ f gf) (θ : E) :
    HasFDerivAt f (innerSL ℝ (gf θ)) θ := h.2.1 θ
/-- The gradient field `gf` is globally `ζ`-Lipschitz. -/
theorem lipschitz {ζ : ℝ} {f : E → ℝ} {gf : E → E} (h : IsZetaSmooth ζ f gf) (θ₁ θ₂ : E) :
    ‖gf θ₁ - gf θ₂‖ ≤ ζ * ‖θ₁ - θ₂‖ := h.2.2 θ₁ θ₂
/-- Monotonicity of `IsZetaSmooth` in the smoothness parameter `ζ₁ ≤ ζ₂`. -/
theorem mono {ζ₁ ζ₂ : ℝ} {f : E → ℝ} {gf : E → E} (h : IsZetaSmooth ζ₁ f gf) (hζ : ζ₁ ≤ ζ₂) :
    IsZetaSmooth ζ₂ f gf := TauCeti.HasLipschitzGrad.mono h hζ
/-- Every `ζ`-smooth function is globally continuous. -/
theorem continuous {ζ : ℝ} {f : E → ℝ} {gf : E → E} (h : IsZetaSmooth ζ f gf) : Continuous f :=
  TauCeti.HasLipschitzGrad.continuous h
/-- Every `ζ`-Lipschitz gradient field is globally continuous. -/
theorem continuous_grad {ζ : ℝ} {f : E → ℝ} {gf : E → E} (h : IsZetaSmooth ζ f gf) :
    Continuous gf := TauCeti.HasLipschitzGrad.continuous_grad h
/-- Negating a `ζ`-smooth pair preserves `ζ`-smoothness. -/
theorem neg {ζ : ℝ} {f : E → ℝ} {gf : E → E} (h : IsZetaSmooth ζ f gf) :
    IsZetaSmooth ζ (fun θ ↦ -f θ) (fun θ ↦ -gf θ) := TauCeti.HasLipschitzGrad.neg h
/-- Subtracting a constant preserves `IsZetaSmooth`. -/
theorem sub_const {ζ : ℝ} {f : E → ℝ} {gf : E → E} (h : IsZetaSmooth ζ f gf) (c : ℝ) :
    IsZetaSmooth ζ (fun θ ↦ f θ - c) gf :=
  ⟨h.nonneg, fun θ ↦ (h.hasFDerivAt θ).sub_const c, h.lipschitz⟩
/-- Subtracting a `ζ`-smooth function from a constant yields a `ζ`-smooth function with negated
gradient. -/
theorem const_sub {ζ : ℝ} {f : E → ℝ} {gf : E → E} (h : IsZetaSmooth ζ f gf) (c : ℝ) :
    IsZetaSmooth ζ (fun θ ↦ c - f θ) (fun θ ↦ -gf θ) :=
  ⟨h.nonneg, fun θ ↦ by simpa only [map_neg] using (h.hasFDerivAt θ).const_sub c,
    fun θ₁ θ₂ ↦ by rw [neg_sub_neg, norm_sub_rev]; exact h.lipschitz θ₁ θ₂⟩
/-- Every `ζ`-smooth function is `ζ`-weakly convex. -/
theorem isMuWeaklyConvex {ζ : ℝ} {f : E → ℝ} {gf : E → E} (h : IsZetaSmooth ζ f gf) :
    IsMuWeaklyConvex ζ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have h1 := TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq h.neg z x
  have h2 := TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq h.neg z y
  simp only [inner_neg_left] at h1 h2
  have h1' : f z + (ζ / 2) * ‖z‖ ^ 2 ≤
      f x + (ζ / 2) * ‖x‖ ^ 2 - ⟪gf z + ζ • z, x - z⟫ := by
    rw [norm_sub_sq_real] at h1
    have hz : ⟪z, x - z⟫ = ⟪x, z⟫ - ‖z‖ ^ 2 := by
      rw [inner_sub_right, real_inner_comm x z, real_inner_self_eq_norm_sq]
    rw [inner_add_left, real_inner_smul_left, hz]
    have halg : ζ / 2 * (‖x‖ ^ 2 - 2 * ⟪x, z⟫ + ‖z‖ ^ 2) =
        (ζ / 2) * ‖x‖ ^ 2 - (ζ / 2) * ‖z‖ ^ 2 - ζ * (⟪x, z⟫ - ‖z‖ ^ 2) := by ring
    linarith
  have h2' : f z + (ζ / 2) * ‖z‖ ^ 2 ≤
      f y + (ζ / 2) * ‖y‖ ^ 2 - ⟪gf z + ζ • z, y - z⟫ := by
    rw [norm_sub_sq_real] at h2
    have hz : ⟪z, y - z⟫ = ⟪y, z⟫ - ‖z‖ ^ 2 := by
      rw [inner_sub_right, real_inner_comm y z, real_inner_self_eq_norm_sq]
    rw [inner_add_left, real_inner_smul_left, hz]
    have halg : ζ / 2 * (‖y‖ ^ 2 - 2 * ⟪y, z⟫ + ‖z‖ ^ 2) =
        (ζ / 2) * ‖y‖ ^ 2 - (ζ / 2) * ‖z‖ ^ 2 - ζ * (⟪y, z⟫ - ‖z‖ ^ 2) := by ring
    linarith
  have hcomb : a * ⟪gf z + ζ • z, x - z⟫ + b * ⟪gf z + ζ • z, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hzero : a • (x - z) + b • (y - z) = 0 := by
      rw [smul_sub, smul_sub, show a • x - a • z + (b • y - b • z) =
        (a • x + b • y) - (a + b) • z by rw [add_smul]; abel, hab, one_smul, sub_self]
    rw [hzero, inner_zero_right]
  have hm1 := mul_le_mul_of_nonneg_left h1' ha
  have hm2 := mul_le_mul_of_nonneg_left h2' hb
  rw [mul_sub] at hm1 hm2
  simp only [smul_eq_mul]
  have hsum_z : a * (f z + (ζ / 2) * ‖z‖ ^ 2) + b * (f z + (ζ / 2) * ‖z‖ ^ 2) =
      f z + (ζ / 2) * ‖z‖ ^ 2 := by
    rw [← add_mul, hab, one_mul]
  linarith

end IsZetaSmooth
end Smoothness
end Assumptions

/-! ### Log-sum-exp convexity and weak-convexity preservation -/

section LogSumExpConvexity
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum parameter `max_{i ∈ ι} v_i` across a nonempty finite index type `ι`. -/
noncomputable def maxParam (v : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty v
/-- Definitional equality for `maxParam`. -/
theorem maxParam_def (v : ι → ℝ) : maxParam v = Finset.univ.sup' Finset.univ_nonempty v := rfl
/-- Each component `v i` is bounded above by `maxParam v`. -/
theorem le_maxParam (v : ι → ℝ) (i : ι) : v i ≤ maxParam v :=
  Finset.le_sup' v (Finset.mem_univ i)
/-- Upper bound criterion for `maxParam`. -/
@[simp, grind =] theorem maxParam_le_iff {v : ι → ℝ} {c : ℝ} :
    maxParam v ≤ c ↔ ∀ i : ι, v i ≤ c := by simp [maxParam]

/-- If `v` is componentwise nonnegative, then `0 ≤ maxParam v`. -/
theorem maxParam_nonneg {v : ι → ℝ} (hv : ∀ i : ι, 0 ≤ v i) : 0 ≤ maxParam v := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; exact (hv i₀).trans (le_maxParam v i₀)

private lemma exp_convex_comb_le {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.exp (a * x + b * y) ≤ a * Real.exp x + b * Real.exp y := by
  have h1 := Real.add_one_le_exp (b * (x - y))
  have h2 := Real.add_one_le_exp (a * (y - x))
  have he1 : Real.exp (a * x + b * y) * Real.exp (b * (x - y)) = Real.exp x := by
    rw [← Real.exp_add, show a * x + b * y + b * (x - y) = (a + b) * x by ring, hab, one_mul]
  have he2 : Real.exp (a * x + b * y) * Real.exp (a * (y - x)) = Real.exp y := by
    rw [← Real.exp_add, show a * x + b * y + a * (y - x) = (a + b) * y by ring, hab, one_mul]
  have hm1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha (Real.exp_nonneg (a * x + b * y)))
  have hm2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hb (Real.exp_nonneg (a * x + b * y)))
  nlinarith [Real.exp_pos (a * x + b * y)]

private lemma sum_exp_pos (x : ι → ℝ) : 0 < ∑ i : ι, Real.exp (x i) :=
  Finset.sum_pos (fun i _ ↦ Real.exp_pos (x i)) Finset.univ_nonempty

private lemma log_sum_exp_convex_comb_le (x y : ι → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.log (∑ i : ι, Real.exp (a * x i + b * y i)) ≤
      a * Real.log (∑ i : ι, Real.exp (x i)) + b * Real.log (∑ i : ι, Real.exp (y i)) := by
  set X : ℝ := Real.log (∑ i : ι, Real.exp (x i))
  set Y : ℝ := Real.log (∑ i : ι, Real.exp (y i))
  have hX : Real.exp X = ∑ i : ι, Real.exp (x i) := Real.exp_log (sum_exp_pos x)
  have hY : Real.exp Y = ∑ i : ι, Real.exp (y i) := Real.exp_log (sum_exp_pos y)
  have hpt : ∀ i : ι,
      Real.exp ((a * x i + b * y i) - (a * X + b * Y)) ≤
        a * Real.exp (x i - X) + b * Real.exp (y i - Y) := fun i ↦ by
    rw [show (a * x i + b * y i) - (a * X + b * Y) = a * (x i - X) + b * (y i - Y) by ring]
    exact exp_convex_comb_le ha hb hab
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  have hlhs : (∑ i : ι, Real.exp ((a * x i + b * y i) - (a * X + b * Y))) =
      (∑ i : ι, Real.exp (a * x i + b * y i)) / Real.exp (a * X + b * Y) := by
    simp only [Real.exp_sub, Finset.sum_div]
  have hrhs : (∑ i : ι, (a * Real.exp (x i - X) + b * Real.exp (y i - Y))) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [Real.exp_sub, ← Finset.sum_div, ← hX, ← hY,
      div_self (Real.exp_pos X).ne', div_self (Real.exp_pos Y).ne', mul_one, hab]
  rw [hlhs, hrhs, div_le_one (Real.exp_pos (a * X + b * Y))] at hsum
  have hlog := Real.log_le_log (sum_exp_pos fun i ↦ a * x i + b * y i) hsum
  rwa [Real.log_exp] at hlog

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The log-sum-exp composition `θ ↦ log (∑ i, exp (f i θ))` preserves convexity on `Set.univ`. -/
theorem convexOn_log_sum_exp {f : ι → E → ℝ} (hf : ∀ i : ι, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun θ : E ↦ Real.log (∑ i : ι, Real.exp (f i θ))) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  have hmono : (∑ i : ι, Real.exp (f i (a • θ₁ + b • θ₂))) ≤
      ∑ i : ι, Real.exp (a * f i θ₁ + b * f i θ₂) :=
    Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.2
      (by simpa only [smul_eq_mul] using (hf i).2 (mem_univ θ₁) (mem_univ θ₂) ha hb hab)
  have hle1 := Real.log_le_log (sum_exp_pos fun i ↦ f i (a • θ₁ + b • θ₂)) hmono
  have hle2 := log_sum_exp_convex_comb_le (fun i ↦ f i θ₁) (fun i ↦ f i θ₂) ha hb hab
  simpa only [smul_eq_mul] using hle1.trans hle2

/-- Log-sum-exp preserves weak convexity: if each `Ltilde i` is `(μ i)`-weakly convex, then
`θ ↦ log (∑ i, exp (Ltilde i θ))` is `(maxParam μ)`-weakly convex. -/
theorem isMuWeaklyConvex_log_sum_exp {μ : ι → ℝ} {Ltilde : ι → E → ℝ}
    (h : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) :
    IsMuWeaklyConvex (maxParam μ) (fun θ : E ↦ Real.log (∑ i : ι, Real.exp (Ltilde i θ))) := by
  have hconv : ConvexOn ℝ Set.univ (fun θ : E ↦
      Real.log (∑ i : ι, Real.exp (Ltilde i θ + (maxParam μ / 2) * ‖θ‖ ^ 2))) :=
    convexOn_log_sum_exp fun i ↦ (h i).mono (le_maxParam μ i)
  refine hconv.congr fun θ _ ↦ ?_
  dsimp only
  have hfac : (∑ i : ι, Real.exp (Ltilde i θ + (maxParam μ / 2) * ‖θ‖ ^ 2)) =
      (∑ i : ι, Real.exp (Ltilde i θ)) * Real.exp ((maxParam μ / 2) * ‖θ‖ ^ 2) := by
    simp only [Real.exp_add, ← Finset.sum_mul]
  rw [hfac, Real.log_mul (sum_exp_pos fun i ↦ Ltilde i θ).ne' (Real.exp_pos _).ne', Real.log_exp]

/-- Scaled log-sum-exp weak convexity: if each `Ltilde i` is `(μ i)`-weakly convex and `0 < τ`,
then for any fixed `θ : E`,
`θ' ↦ τ * log (∑ i, exp ((Ltilde i θ' - Ltilde i θ) / τ))` is `(maxParam μ)`-weakly convex. -/
theorem isMuWeaklyConvex_tau_log_sum_exp {μ : ι → ℝ} {Ltilde : ι → E → ℝ} {τ : ℝ}
    (h : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (θ : E) :
    IsMuWeaklyConvex (maxParam μ)
      (fun θ' : E ↦ τ * Real.log (∑ i : ι, Real.exp ((Ltilde i θ' - Ltilde i θ) / τ))) := by
  have hlse : IsMuWeaklyConvex (maxParam fun i ↦ μ i / τ)
      (fun θ' : E ↦ Real.log (∑ i : ι, Real.exp ((Ltilde i θ' - Ltilde i θ) / τ))) :=
    isMuWeaklyConvex_log_sum_exp fun i ↦ ((h i).sub_const (Ltilde i θ)).div_const hτ
  have hle : maxParam (fun i ↦ μ i / τ) ≤ maxParam μ / τ :=
    maxParam_le_iff.2 fun i ↦ div_le_div_of_nonneg_right (le_maxParam μ i) hτ.le
  have hmul := (hlse.mono hle).const_mul hτ.le
  rwa [mul_div_cancel₀ (maxParam μ) hτ.ne'] at hmul

end LogSumExpConvexity

/-! ### Surrogate objectives `u_λ`, `h_{λ,τ}`, `v_{λ,τ}` and inner minimizer uniqueness -/

section SurrogateAndInnerMin

section Definitions
variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Pointwise inner term `min_{i ∈ ι} (Ltilde_i(θ) - Ltilde_i(θ')) - (λ / 2) ‖θ - θ'‖^2` of the
regularized merit function `u_λ`. -/
noncomputable def uLambdaTerm (lam : ℝ) (Ltilde : ι → E → ℝ) (θ θ' : E) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Ltilde i θ - Ltilde i θ') -
    (lam / 2) * ‖θ - θ'‖ ^ 2
/-- Definitional equality for `uLambdaTerm`. -/
theorem uLambdaTerm_def (lam : ℝ) (Ltilde : ι → E → ℝ) (θ θ' : E) :
    uLambdaTerm lam Ltilde θ θ' =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Ltilde i θ - Ltilde i θ') -
        (lam / 2) * ‖θ - θ'‖ ^ 2 := rfl
/-- Evaluation of `uLambdaTerm`. -/
theorem uLambdaTerm_apply (lam : ℝ) (Ltilde : ι → E → ℝ) (θ θ' : E) :
    uLambdaTerm lam Ltilde θ θ' =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Ltilde i θ - Ltilde i θ') -
        (lam / 2) * ‖θ - θ'‖ ^ 2 := rfl
/-- Along the diagonal `θ' = θ`, `uLambdaTerm lam Ltilde θ θ = 0`. -/
@[simp, grind =] theorem uLambdaTerm_self (lam : ℝ) (Ltilde : ι → E → ℝ) (θ : E) :
    uLambdaTerm lam Ltilde θ θ = 0 := by simp [uLambdaTerm]

/-- Regularized merit function `u_λ(θ) = ⨆ θ', uLambdaTerm lam Ltilde θ θ'`. -/
noncomputable def uLambda (lam : ℝ) (Ltilde : ι → E → ℝ) (θ : E) : ℝ :=
  ⨆ θ' : E, uLambdaTerm lam Ltilde θ θ'
/-- Definitional equality for `uLambda`. -/
theorem uLambda_def (lam : ℝ) (Ltilde : ι → E → ℝ) (θ : E) :
    uLambda lam Ltilde θ = ⨆ θ' : E, uLambdaTerm lam Ltilde θ θ' := rfl
/-- Evaluation of `uLambda`. -/
@[simp, grind =] theorem uLambda_apply (lam : ℝ) (Ltilde : ι → E → ℝ) (θ : E) :
    uLambda lam Ltilde θ = ⨆ θ' : E, uLambdaTerm lam Ltilde θ θ' := rfl

end Definitions

section SaddleDefinitions
variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]

/-- Log-sum-exp regularized saddle function
`h_{λ,τ}(θ, θ') = τ * log (∑ i, exp ((Ltilde_i(θ') - Ltilde_i(θ)) / τ)) + (λ / 2) * ‖θ - θ'‖^2`,
expressed on the canonical carrier `Finset.logSumExp`. -/
noncomputable def hLambdaTau (lam τ : ℝ) (Ltilde : ι → E → ℝ) (θ θ' : E) : ℝ :=
  τ * Finset.univ.logSumExp (fun i : ι ↦ (Ltilde i θ' - Ltilde i θ) / τ) +
    (lam / 2) * ‖θ - θ'‖ ^ 2
/-- Definitional equality for `hLambdaTau`. -/
theorem hLambdaTau_def (lam τ : ℝ) (Ltilde : ι → E → ℝ) (θ θ' : E) :
    hLambdaTau lam τ Ltilde θ θ' =
      τ * Real.log (∑ i : ι, Real.exp ((Ltilde i θ' - Ltilde i θ) / τ)) +
        (lam / 2) * ‖θ - θ'‖ ^ 2 := rfl
/-- Evaluation of `hLambdaTau`. -/
theorem hLambdaTau_apply (lam τ : ℝ) (Ltilde : ι → E → ℝ) (θ θ' : E) :
    hLambdaTau lam τ Ltilde θ θ' =
      τ * Real.log (∑ i : ι, Real.exp ((Ltilde i θ' - Ltilde i θ) / τ)) +
        (lam / 2) * ‖θ - θ'‖ ^ 2 := rfl
/-- Along the diagonal `θ' = θ`, `hLambdaTau lam τ Ltilde θ θ = τ * log |ι|`. -/
@[simp, grind =] theorem hLambdaTau_self (lam τ : ℝ) (Ltilde : ι → E → ℝ) (θ : E) :
    hLambdaTau lam τ Ltilde θ θ = τ * Real.log (Fintype.card ι : ℝ) := by
  simp [hLambdaTau_def]

/-- Smoothed and regularized surrogate objective `v_{λ,τ}(θ) = - ⨅ θ', h_{λ,τ}(θ, θ')`. -/
noncomputable def vLambdaTau (lam τ : ℝ) (Ltilde : ι → E → ℝ) (θ : E) : ℝ :=
  - (⨅ θ' : E, hLambdaTau lam τ Ltilde θ θ')
/-- Definitional equality for `vLambdaTau`. -/
theorem vLambdaTau_def (lam τ : ℝ) (Ltilde : ι → E → ℝ) (θ : E) :
    vLambdaTau lam τ Ltilde θ = - (⨅ θ' : E, hLambdaTau lam τ Ltilde θ θ') := rfl
/-- Evaluation of `vLambdaTau`. -/
@[simp, grind =] theorem vLambdaTau_apply (lam τ : ℝ) (Ltilde : ι → E → ℝ) (θ : E) :
    vLambdaTau lam τ Ltilde θ = - (⨅ θ' : E, hLambdaTau lam τ Ltilde θ θ') := rfl

/-- Saddle-point reformulation identity:
`⨅ θ, v_{λ,τ}(θ) = - ⨆ θ, ⨅ θ', h_{λ,τ}(θ, θ')`. -/
theorem iInf_vLambdaTau_eq_neg_iSup_iInf (lam τ : ℝ) (Ltilde : ι → E → ℝ) :
    (⨅ θ : E, vLambdaTau lam τ Ltilde θ) =
      - (⨆ θ : E, ⨅ θ' : E, hLambdaTau lam τ Ltilde θ θ') := by
  let f : E → ℝ := fun θ ↦ ⨅ θ' : E, hLambdaTau lam τ Ltilde θ θ'
  change (⨅ θ : E, -f θ) = -(⨆ θ : E, f θ)
  rcases isEmpty_or_nonempty E with hempty | hne
  · have : IsEmpty E := hempty
    simp [iInf, iSup, Set.range_eq_empty, Real.sInf_empty, Real.sSup_empty]
  · have : Nonempty E := hne
    by_cases hbdd : BddAbove (Set.range f)
    · have hbdd' : BddBelow (Set.range fun θ : E ↦ -f θ) := by
        obtain ⟨M, hM⟩ := hbdd
        refine ⟨-M, ?_⟩
        rintro _ ⟨θ, rfl⟩
        exact neg_le_neg (hM ⟨θ, rfl⟩)
      refine le_antisymm ?_ ?_
      · rw [le_neg]
        exact ciSup_le fun θ ↦ by
          rw [le_neg]
          exact ciInf_le hbdd' θ
      · exact le_ciInf fun θ ↦ neg_le_neg (le_ciSup hbdd θ)
    · have hbdd' : ¬ BddBelow (Set.range fun θ : E ↦ -f θ) := by
        intro ⟨b, hb⟩
        apply hbdd
        refine ⟨-b, ?_⟩
        rintro _ ⟨θ, rfl⟩
        have h : b ≤ -f θ := hb ⟨θ, rfl⟩
        linarith
      rw [iInf, csInf_of_not_bddBelow hbdd', Real.sInf_empty,
        iSup, csSup_of_not_bddAbove hbdd, Real.sSup_empty, neg_zero]

/-- The inner minimizer selection `θ^*_{λ,τ}(θ) = argmin_{θ' ∈ E} h_{λ,τ}(θ, θ')` (defaulting to
`θ` outside the strongly convex regime). -/
noncomputable def thetaStar (lam τ : ℝ) (Ltilde : ι → E → ℝ) (θ : E) : E :=
  @dite _ (∃ θ', IsMinOn (hLambdaTau lam τ Ltilde θ) Set.univ θ') (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ θ)
/-- Definitional equality for `thetaStar`. -/
theorem thetaStar_def (lam τ : ℝ) (Ltilde : ι → E → ℝ) (θ : E) :
    thetaStar lam τ Ltilde θ =
      @dite _ (∃ θ', IsMinOn (hLambdaTau lam τ Ltilde θ) Set.univ θ') (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ θ) := rfl

end SaddleDefinitions

section InnerMinimizer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [InnerProductSpace ℝ E] in
/-- If each `Ltilde i` is continuous, then `θ' ↦ hLambdaTau lam τ Ltilde θ θ'` is continuous. -/
theorem continuous_hLambdaTau_thetaPrime {lam τ : ℝ} {Ltilde : ι → E → ℝ}
    (hcont : ∀ i : ι, Continuous (Ltilde i)) (θ : E) :
    Continuous (hLambdaTau lam τ Ltilde θ) := by
  have hfun : hLambdaTau lam τ Ltilde θ = fun θ' : E ↦
      τ * Real.log (∑ i : ι, Real.exp ((Ltilde i θ' - Ltilde i θ) / τ)) +
        (lam / 2) * ‖θ - θ'‖ ^ 2 := funext fun _ ↦ rfl
  rw [hfun]
  have hsum_cont :
      Continuous (fun θ' : E ↦ ∑ i : ι, Real.exp ((Ltilde i θ' - Ltilde i θ) / τ)) := by fun_prop
  have hlog_cont :
      Continuous (fun θ' : E ↦ Real.log (∑ i : ι, Real.exp ((Ltilde i θ' - Ltilde i θ) / τ))) :=
    hsum_cont.log fun θ' ↦ (sum_exp_pos fun i ↦ (Ltilde i θ' - Ltilde i θ) / τ).ne'
  exact (continuous_const.mul hlog_cont).add
    (continuous_const.mul (((continuous_const.sub continuous_id).norm).pow 2))

/-- Uniform `(lam - maxParam μ)`-strong convexity of `θ' ↦ h_{λ,τ}(θ, θ')` under `(μ i)`-weak
convexity of `Ltilde i` and `0 < τ`. -/
theorem strongConvexOn_hLambdaTau_thetaPrime {μ : ι → ℝ} {Ltilde : ι → E → ℝ} {lam τ : ℝ}
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (θ : E) :
    StrongConvexOn Set.univ (lam - maxParam μ) (hLambdaTau lam τ Ltilde θ) := by
  rw [strongConvexOn_iff_convex]
  have hlse : ConvexOn ℝ Set.univ (fun θ' : E ↦
      τ * Real.log (∑ i : ι, Real.exp ((Ltilde i θ' - Ltilde i θ) / τ)) +
        (maxParam μ / 2) * ‖θ'‖ ^ 2) :=
    isMuWeaklyConvex_tau_log_sum_exp hμ hτ θ
  refine (hlse.add (convexOn_univ_affine_inner (-lam) θ ((lam / 2) * ‖θ‖ ^ 2))).congr fun θ' _ ↦ ?_
  simp only [Pi.add_apply, hLambdaTau_def, norm_sub_rev θ θ', norm_sub_sq_real]; ring

/-- Strict convexity of `θ' ↦ h_{λ,τ}(θ, θ')` whenever `0 < τ` and `maxParam μ < lam`. -/
theorem strictConvexOn_hLambdaTau_thetaPrime {μ : ι → ℝ} {Ltilde : ι → E → ℝ} {lam τ : ℝ}
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (hlam : maxParam μ < lam)
    (θ : E) : StrictConvexOn ℝ Set.univ (hLambdaTau lam τ Ltilde θ) :=
  (strongConvexOn_hLambdaTau_thetaPrime hμ hτ θ).strictConvexOn (sub_pos.2 hlam)

/-- Lower boundedness of `θ' ↦ h_{λ,τ}(θ, θ')` on `Set.univ` when `0 < τ`, `maxParam μ < lam`,
and each `Ltilde i` is continuous and `(μ i)`-weakly convex. -/
theorem bddBelow_range_hLambdaTau {μ : ι → ℝ} {Ltilde : ι → E → ℝ} {lam τ : ℝ}
    (hcont : ∀ i : ι, Continuous (Ltilde i))
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (hlam : maxParam μ < lam)
    (θ : E) : BddBelow (Set.range (hLambdaTau lam τ Ltilde θ)) := by
  have hsc : StrongConcaveOn Set.univ (lam - maxParam μ) (-hLambdaTau lam τ Ltilde θ) := by
    rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg, neg_neg]
    exact strongConvexOn_hLambdaTau_thetaPrime hμ hτ θ
  have hbdd := Optimization.bddAbove_image_of_strongConcaveOn
    (continuous_hLambdaTau_thetaPrime hcont θ).neg.continuousOn hsc (sub_pos.2 hlam)
  rw [Set.image_univ] at hbdd
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨-M, ?_⟩; rintro _ ⟨θ', rfl⟩
  linarith [show -hLambdaTau lam τ Ltilde θ θ' ≤ M from hM ⟨θ', rfl⟩]

/-- Existence and uniqueness of the inner minimizer `θ^*_{λ,τ}(θ)` of `θ' ↦ h_{λ,τ}(θ, θ')` on a
complete real inner product space when `0 < τ` and `maxParam μ < lam`. -/
theorem existsUnique_isMinOn_hLambdaTau [CompleteSpace E] {μ : ι → ℝ} {Ltilde : ι → E → ℝ}
    {lam τ : ℝ} (hcont : ∀ i : ι, Continuous (Ltilde i))
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (hlam : maxParam μ < lam)
    (θ : E) : ∃! θStar : E, IsMinOn (hLambdaTau lam τ Ltilde θ) Set.univ θStar := by
  have hsc : StrongConcaveOn Set.univ (lam - maxParam μ) (-hLambdaTau lam τ Ltilde θ) := by
    rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg, neg_neg]
    exact strongConvexOn_hLambdaTau_thetaPrime hμ hτ θ
  have hex := Optimization.existsUnique_isMaxOn_of_strongConcaveOn
    Set.univ_nonempty isClosed_univ
    (continuous_hLambdaTau_thetaPrime hcont θ).neg.continuousOn hsc (sub_pos.2 hlam)
  have hiff : ∀ u : E,
      (u ∈ Set.univ ∧ IsMaxOn (-hLambdaTau lam τ Ltilde θ) Set.univ u) ↔
        IsMinOn (hLambdaTau lam τ Ltilde θ) Set.univ u := fun u ↦ by
    simp only [mem_univ, true_and, IsMaxOn, IsMinOn, IsMaxFilter, IsMinFilter,
      eventually_principal, Pi.neg_apply, neg_le_neg_iff]
  simpa only [hiff] using hex

/-- Finite-dimensional Lemma 5.6: on any finite-dimensional real inner product
space (such as $\mathbb{R}^d$), weak convexity alone (with `0 < τ` and `maxParam μ < lam`)
guarantees continuity of each `Ltilde i` and therefore existence and uniqueness of the inner
minimizer `θ^*_{λ,τ}(θ)`. -/
theorem existsUnique_isMinOn_hLambdaTau_of_finiteDimensional [FiniteDimensional ℝ E]
    {μ : ι → ℝ} {Ltilde : ι → E → ℝ} {lam τ : ℝ}
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (hlam : maxParam μ < lam)
    (θ : E) : ∃! θStar : E, IsMinOn (hLambdaTau lam τ Ltilde θ) Set.univ θStar :=
  existsUnique_isMinOn_hLambdaTau (fun i ↦ (hμ i).continuous) hμ hτ hlam θ

/-- Under the inner strong convexity hypotheses, `thetaStar lam τ Ltilde θ` is a global
minimizer of `θ' ↦ h_{λ,τ}(θ, θ')`. -/
theorem isMinOn_thetaStar [CompleteSpace E] {μ : ι → ℝ} {Ltilde : ι → E → ℝ} {lam τ : ℝ}
    (hcont : ∀ i : ι, Continuous (Ltilde i))
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (hlam : maxParam μ < lam)
    (θ : E) : IsMinOn (hLambdaTau lam τ Ltilde θ) Set.univ (thetaStar lam τ Ltilde θ) := by
  have hex : ∃ θ', IsMinOn (hLambdaTau lam τ Ltilde θ) Set.univ θ' :=
    (existsUnique_isMinOn_hLambdaTau hcont hμ hτ hlam θ).exists
  rw [thetaStar_def]; split_ifs; exact Classical.choose_spec hex

/-- Pointwise minimality of `thetaStar lam τ Ltilde θ` for `h_{λ,τ}(θ, ·)`. -/
theorem hLambdaTau_thetaStar_le [CompleteSpace E] {μ : ι → ℝ} {Ltilde : ι → E → ℝ}
    {lam τ : ℝ} (hcont : ∀ i : ι, Continuous (Ltilde i))
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (hlam : maxParam μ < lam)
    (θ θ' : E) :
    hLambdaTau lam τ Ltilde θ (thetaStar lam τ Ltilde θ) ≤ hLambdaTau lam τ Ltilde θ θ' :=
  isMinOn_thetaStar hcont hμ hτ hlam θ (mem_univ θ')

/-- Uniqueness characterization of `thetaStar`: any global minimizer of `θ' ↦ h_{λ,τ}(θ, θ')`
coincides with `thetaStar lam τ Ltilde θ`. -/
theorem thetaStar_unique [CompleteSpace E] {μ : ι → ℝ} {Ltilde : ι → E → ℝ} {lam τ : ℝ}
    (hcont : ∀ i : ι, Continuous (Ltilde i))
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (hlam : maxParam μ < lam)
    {θ θ' : E} (hmin : IsMinOn (hLambdaTau lam τ Ltilde θ) Set.univ θ') :
    θ' = thetaStar lam τ Ltilde θ :=
  (existsUnique_isMinOn_hLambdaTau hcont hμ hτ hlam θ).unique hmin
    (isMinOn_thetaStar hcont hμ hτ hlam θ)

/-- The infimum `⨅ θ', h_{λ,τ}(θ, θ')` is attained at `thetaStar lam τ Ltilde θ`. -/
theorem iInf_hLambdaTau_eq_thetaStar [CompleteSpace E] {μ : ι → ℝ} {Ltilde : ι → E → ℝ}
    {lam τ : ℝ} (hcont : ∀ i : ι, Continuous (Ltilde i))
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (hlam : maxParam μ < lam)
    (θ : E) :
    (⨅ θ' : E, hLambdaTau lam τ Ltilde θ θ') =
      hLambdaTau lam τ Ltilde θ (thetaStar lam τ Ltilde θ) := by
  refine le_antisymm ?_ (le_ciInf fun θ' ↦ hLambdaTau_thetaStar_le hcont hμ hτ hlam θ θ')
  exact ciInf_le ⟨hLambdaTau lam τ Ltilde θ (thetaStar lam τ Ltilde θ), by
    rintro _ ⟨θ', rfl⟩; exact hLambdaTau_thetaStar_le hcont hμ hτ hlam θ θ'⟩
    (thetaStar lam τ Ltilde θ)

/-- Evaluation of the outer surrogate objective `v_{λ,τ}(θ)` at the unique inner minimizer
`thetaStar lam τ Ltilde θ`. -/
theorem vLambdaTau_eq_neg_hLambdaTau_thetaStar [CompleteSpace E] {μ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {lam τ : ℝ} (hcont : ∀ i : ι, Continuous (Ltilde i))
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (hlam : maxParam μ < lam)
    (θ : E) :
    vLambdaTau lam τ Ltilde θ = -hLambdaTau lam τ Ltilde θ (thetaStar lam τ Ltilde θ) := by
  rw [vLambdaTau_def, iInf_hLambdaTau_eq_thetaStar hcont hμ hτ hlam θ]

end InnerMinimizer
end SurrogateAndInnerMin

/-! ### Softmax weights and smoothness of log-sum-exp smoothing -/

section LseSmoothness

section Weights
variable {E : Type*} {ι : Type*} [Fintype ι]

/-- Softmax weight `p_i(Ltilde(θ)) = exp(Ltilde_i(θ) / μ) / ∑_j exp(Ltilde_j(θ) / μ)`,
expressed on the canonical carrier `Finset.softmax`. -/
noncomputable def lseWeight (μ : ℝ) (Ltilde : ι → E → ℝ) (i : ι) (θ : E) : ℝ :=
  Finset.univ.softmax (fun j : ι ↦ Ltilde j θ / μ) i
/-- Definitional equality for `lseWeight`. -/
theorem lseWeight_def (μ : ℝ) (Ltilde : ι → E → ℝ) (i : ι) (θ : E) :
    lseWeight μ Ltilde i θ =
      Real.exp (Ltilde i θ / μ) / ∑ j : ι, Real.exp (Ltilde j θ / μ) := rfl
/-- Evaluation of `lseWeight`. -/
theorem lseWeight_apply (μ : ℝ) (Ltilde : ι → E → ℝ) (i : ι) (θ : E) :
    lseWeight μ Ltilde i θ =
      Real.exp (Ltilde i θ / μ) / ∑ j : ι, Real.exp (Ltilde j θ / μ) := rfl

/-- Log-sum-exp smoothing function `g_μ(θ) = μ * log (∑ i, exp (Ltilde_i(θ) / μ))`, expressed on
the canonical carrier `Finset.logSumExp`. -/
noncomputable def gMu (μ : ℝ) (Ltilde : ι → E → ℝ) (θ : E) : ℝ :=
  μ * Finset.univ.logSumExp (fun i : ι ↦ Ltilde i θ / μ)
/-- Definitional equality for `gMu`. -/
theorem gMu_def (μ : ℝ) (Ltilde : ι → E → ℝ) (θ : E) :
    gMu μ Ltilde θ = μ * Real.log (∑ i : ι, Real.exp (Ltilde i θ / μ)) := rfl
/-- Evaluation of `gMu`. -/
@[simp, grind =] theorem gMu_apply (μ : ℝ) (Ltilde : ι → E → ℝ) (θ : E) :
    gMu μ Ltilde θ = μ * Real.log (∑ i : ι, Real.exp (Ltilde i θ / μ)) := rfl

variable [Nonempty ι]

/-- Every softmax weight `lseWeight μ Ltilde i θ` is strictly positive. -/
theorem lseWeight_pos (μ : ℝ) (Ltilde : ι → E → ℝ) (i : ι) (θ : E) : 0 < lseWeight μ Ltilde i θ :=
  div_pos (Real.exp_pos _) (sum_exp_pos fun j ↦ Ltilde j θ / μ)
/-- Every softmax weight `lseWeight μ Ltilde i θ` is nonnegative. -/
theorem lseWeight_nonneg (μ : ℝ) (Ltilde : ι → E → ℝ) (i : ι) (θ : E) :
    0 ≤ lseWeight μ Ltilde i θ := (lseWeight_pos μ Ltilde i θ).le
/-- The softmax weights `lseWeight μ Ltilde i θ` sum to `1` over `i : ι`. -/
@[simp] theorem sum_lseWeight_eq_one (μ : ℝ) (Ltilde : ι → E → ℝ) (θ : E) :
    (∑ i : ι, lseWeight μ Ltilde i θ) = 1 := by
  simp only [lseWeight_def, ← Finset.sum_div]
  exact div_self (sum_exp_pos fun j ↦ Ltilde j θ / μ).ne'

end Weights

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- Gradient field `∇g_μ(θ) = ∑ i, lseWeight μ Ltilde i θ • gL_i(θ)` of `g_μ`. -/
noncomputable def gMuGrad (μ : ℝ) (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ : E) : E :=
  ∑ i : ι, lseWeight μ Ltilde i θ • gL i θ
/-- Definitional equality for `gMuGrad`. -/
theorem gMuGrad_def (μ : ℝ) (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ : E) :
    gMuGrad μ Ltilde gL θ = ∑ i : ι, lseWeight μ Ltilde i θ • gL i θ := rfl
/-- Evaluation of `gMuGrad`. -/
@[simp, grind =] theorem gMuGrad_apply (μ : ℝ) (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ : E) :
    gMuGrad μ Ltilde gL θ = ∑ i : ι, lseWeight μ Ltilde i θ • gL i θ := rfl

private lemma abs_weighted_cov_le {p s d : ι → ℝ} {S D : ℝ}
    (hp : ∀ i : ι, 0 ≤ p i) (hpsum : (∑ i : ι, p i) = 1) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hs : ∀ i : ι, |s i| ≤ S) (hd : ∀ i : ι, |d i| ≤ D) :
    |(∑ i : ι, p i * s i * d i) - (∑ i : ι, p i * s i) * (∑ i : ι, p i * d i)| ≤ S * D := by
  by_cases hSD : S * D = 0
  · rcases mul_eq_zero.1 hSD with hS0 | hD0
    · have hs0 : ∀ i : ι, s i = 0 := fun i ↦ abs_nonpos_iff.1 (by linarith [hs i])
      simp [hs0, hSD]
    · have hd0 : ∀ i : ι, d i = 0 := fun i ↦ abs_nonpos_iff.1 (by linarith [hd i])
      simp [hd0, hSD]
  · have hSD_pos : 0 < S * D := lt_of_le_of_ne (mul_nonneg hS hD) (Ne.symm hSD)
    have hSDpos : 0 < 2 * S * D := by linarith
    set sBar : ℝ := ∑ i : ι, p i * s i
    set dBar : ℝ := ∑ i : ι, p i * d i
    have hcov : (∑ i : ι, p i * (s i - sBar) * (d i - dBar)) =
        (∑ i : ι, p i * s i * d i) - sBar * dBar := by
      have h1 : (∑ i : ι, p i * (s i - sBar) * (d i - dBar)) =
          (∑ i : ι, p i * s i * d i) - dBar * (∑ i : ι, p i * s i) -
            sBar * (∑ i : ι, p i * d i) + sBar * dBar * (∑ i : ι, p i) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, hpsum]; ring
    have hvar_s : (∑ i : ι, p i * (s i - sBar) ^ 2) ≤ S ^ 2 := by
      have hid : (∑ i : ι, p i * (s i - sBar) ^ 2) = (∑ i : ι, p i * s i ^ 2) - sBar ^ 2 := by
        have h1 : (∑ i : ι, p i * (s i - sBar) ^ 2) =
            (∑ i : ι, p i * s i ^ 2) - 2 * sBar * (∑ i : ι, p i * s i) +
              sBar ^ 2 * (∑ i : ι, p i) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h1, hpsum]; ring
      have hbd : (∑ i : ι, p i * s i ^ 2) ≤ S ^ 2 := by
        calc
          (∑ i : ι, p i * s i ^ 2) ≤ ∑ i : ι, p i * S ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (sq_le_sq.2 (by rw [abs_of_nonneg hS]; exact hs i)) (hp i)
          _ = (∑ i : ι, p i) * S ^ 2 := by rw [← Finset.sum_mul]
          _ = S ^ 2 := by rw [hpsum, one_mul]
      nlinarith [sq_nonneg sBar]
    have hvar_d : (∑ i : ι, p i * (d i - dBar) ^ 2) ≤ D ^ 2 := by
      have hid : (∑ i : ι, p i * (d i - dBar) ^ 2) = (∑ i : ι, p i * d i ^ 2) - dBar ^ 2 := by
        have h1 : (∑ i : ι, p i * (d i - dBar) ^ 2) =
            (∑ i : ι, p i * d i ^ 2) - 2 * dBar * (∑ i : ι, p i * d i) +
              dBar ^ 2 * (∑ i : ι, p i) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h1, hpsum]; ring
      have hbd : (∑ i : ι, p i * d i ^ 2) ≤ D ^ 2 := by
        calc
          (∑ i : ι, p i * d i ^ 2) ≤ ∑ i : ι, p i * D ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (sq_le_sq.2 (by rw [abs_of_nonneg hD]; exact hd i)) (hp i)
          _ = (∑ i : ι, p i) * D ^ 2 := by rw [← Finset.sum_mul]
          _ = D ^ 2 := by rw [hpsum, one_mul]
      nlinarith [sq_nonneg dBar]
    have hupper : 2 * S * D * ((∑ i : ι, p i * s i * d i) - sBar * dBar) ≤
        2 * S * D * (S * D) := by
      have hsum : 2 * S * D * (∑ i : ι, p i * (s i - sBar) * (d i - dBar)) ≤
          D ^ 2 * (∑ i : ι, p i * (s i - sBar) ^ 2) +
            S ^ 2 * (∑ i : ι, p i * (d i - dBar) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        linarith [mul_nonneg (hp i) (sq_nonneg (D * (s i - sBar) - S * (d i - dBar)))]
      rw [hcov] at hsum; nlinarith [sq_nonneg S, sq_nonneg D]
    have hlower : -(2 * S * D * (S * D)) ≤
        2 * S * D * ((∑ i : ι, p i * s i * d i) - sBar * dBar) := by
      have hsum : -(D ^ 2 * (∑ i : ι, p i * (s i - sBar) ^ 2) +
          S ^ 2 * (∑ i : ι, p i * (d i - dBar) ^ 2)) ≤
            2 * S * D * (∑ i : ι, p i * (s i - sBar) * (d i - dBar)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        linarith [mul_nonneg (hp i) (sq_nonneg (D * (s i - sBar) + S * (d i - dBar)))]
      rw [hcov] at hsum; nlinarith [sq_nonneg S, sq_nonneg D]
    exact abs_le.2 ⟨le_of_mul_le_mul_left (by linarith) hSDpos,
      le_of_mul_le_mul_left hupper hSDpos⟩

variable [Nonempty ι]

/-- Fréchet derivative of the log-sum-exp smoothing function `g_μ` at `θ` when `μ ≠ 0`. -/
theorem hasFDerivAt_gMu {μ : ℝ} {Ltilde : ι → E → ℝ} {gL : ι → E → E} {θ : E} (hμ : μ ≠ 0)
    (hd : ∀ i : ι, HasFDerivAt (Ltilde i) (innerSL ℝ (gL i θ)) θ) :
    HasFDerivAt (gMu μ Ltilde) (innerSL ℝ (gMuGrad μ Ltilde gL θ)) θ := by
  have hexp : ∀ i : ι, HasFDerivAt (fun x : E ↦ Real.exp (Ltilde i x / μ))
      (Real.exp (Ltilde i θ / μ) • (μ⁻¹ • innerSL ℝ (gL i θ))) θ := fun i ↦ by
    have hdiv : HasFDerivAt (fun x : E ↦ Ltilde i x / μ) (μ⁻¹ • innerSL ℝ (gL i θ)) θ := by
      simpa only [div_eq_inv_mul] using (hd i).const_mul μ⁻¹
    exact hdiv.exp
  have hsum : HasFDerivAt (fun x : E ↦ ∑ i : ι, Real.exp (Ltilde i x / μ))
      (∑ i : ι, Real.exp (Ltilde i θ / μ) • (μ⁻¹ • innerSL ℝ (gL i θ))) θ :=
    HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hexp i
  have hpos : (∑ i : ι, Real.exp (Ltilde i θ / μ)) ≠ 0 :=
    (sum_exp_pos fun i ↦ Ltilde i θ / μ).ne'
  refine ((hsum.log hpos).const_mul μ).congr_fderiv ?_
  ext v
  simp only [gMuGrad_def, lseWeight_def, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, innerSL_apply_apply, sum_inner, real_inner_smul_left, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hμ, hpos]

private lemma norm_sum_lseWeight_sub_smul_le {μ : ℝ} (hμ : 0 < μ)
    {ℓ : ι → ℝ} {f : ι → E → ℝ} (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (f i))
    {V : ι → E} {M : ℝ} (hM : 0 ≤ M) (hV : ∀ i : ι, ‖V i‖ ≤ M) (θ θ' : E) :
    ‖∑ i : ι, (lseWeight μ f i θ - lseWeight μ f i θ') • V i‖ ≤
      (M * maxParam ℓ / μ) * ‖θ - θ'‖ := by
  set w : E := ∑ i : ι, (lseWeight μ f i θ - lseWeight μ f i θ') • V i
  by_cases hw : w = 0
  · have hℓ0 : 0 ≤ maxParam ℓ := maxParam_nonneg fun i ↦ (hℓ i).nonneg
    have hnonneg : 0 ≤ (M * maxParam ℓ / μ) * ‖θ - θ'‖ := by positivity
    simpa [hw] using hnonneg
  · have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
    set s : ι → ℝ := fun i ↦ ⟪V i, w⟫
    set a : ι → ℝ := fun i ↦ f i θ'
    set d : ι → ℝ := fun i ↦ f i θ - f i θ'
    set S : ℝ := M * ‖w‖
    set D : ℝ := maxParam ℓ * ‖θ - θ'‖
    have hℓ0 : 0 ≤ maxParam ℓ := maxParam_nonneg fun i ↦ (hℓ i).nonneg
    have hS0 : 0 ≤ S := mul_nonneg hM (norm_nonneg w)
    have hD0 : 0 ≤ D := mul_nonneg hℓ0 (norm_nonneg (θ - θ'))
    have hs_bd : ∀ i : ι, |s i| ≤ S := fun i ↦
      (abs_real_inner_le_norm (V i) w).trans (mul_le_mul_of_nonneg_right (hV i) (norm_nonneg w))
    have hd_bd : ∀ i : ι, |d i| ≤ D := fun i ↦
      ((hℓ i).abs_sub_le θ θ').trans
        (mul_le_mul_of_nonneg_right (le_maxParam ℓ i) (norm_nonneg (θ - θ')))
    let E_i : ι → ℝ → ℝ := fun i t ↦ Real.exp ((a i + t * d i) / μ)
    let Z : ℝ → ℝ := fun t ↦ ∑ j : ι, E_i j t
    let p : ℝ → ι → ℝ := fun t i ↦ E_i i t / Z t
    let F : ℝ → ℝ := fun t ↦ ∑ i : ι, p t i * s i
    let F' : ℝ → ℝ := fun t ↦
      (1 / μ) * ((∑ i : ι, p t i * s i * d i) -
        (∑ i : ι, p t i * s i) * (∑ j : ι, p t j * d j))
    have hE_deriv : ∀ (i : ι) (t : ℝ), HasDerivAt (E_i i) (E_i i t * (d i / μ)) t := fun i t ↦
      (by simpa using (((hasDerivAt_id t).mul_const (d i)).const_add (a i)).div_const μ :
        HasDerivAt (fun τ : ℝ ↦ (a i + τ * d i) / μ) (d i / μ) t).exp
    have hZ_deriv : ∀ t : ℝ, HasDerivAt Z (∑ j : ι, E_i j t * (d j / μ)) t := fun t ↦
      HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hE_deriv j t
    have hZ_pos : ∀ t : ℝ, 0 < Z t := fun t ↦ sum_exp_pos fun j ↦ (a j + t * d j) / μ
    have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
      have hsum : HasDerivAt F
          (∑ i : ι, ((E_i i t * (d i / μ) * Z t -
            E_i i t * (∑ j : ι, E_i j t * (d j / μ))) / Z t ^ 2) * s i) t :=
        HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
          ((hE_deriv i t).div (hZ_deriv t) (hZ_pos t).ne').mul_const (s i)
      refine hsum.congr_deriv ?_
      have hZne : Z t ≠ 0 := (hZ_pos t).ne'
      have h1 : (∑ i : ι, (E_i i t * (d i / μ) * Z t -
          E_i i t * ∑ j : ι, E_i j t * (d j / μ)) / Z t ^ 2 * s i) =
          (∑ i : ι, E_i i t * (d i / μ) * Z t / Z t ^ 2 * s i) -
            (∑ i : ι, E_i i t * (∑ j : ι, E_i j t * (d j / μ)) / Z t ^ 2 * s i) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : F' t =
          (∑ i : ι, (1 / μ) * (p t i * s i * d i)) -
            (∑ i : ι, (1 / μ) * (p t i * s i * (∑ j : ι, p t j * d j))) := by
        dsimp only [F']; rw [mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      rw [h1, h2]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [p]; field_simp [hZne]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [p]; field_simp [hZne]
    have hF'_bd : ∀ t : ℝ, ‖F' t‖ ≤ (1 / μ) * (S * D) := fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.2 hμ)]
      refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.2 hμ.le)
      refine abs_weighted_cov_le (fun i ↦ div_nonneg (Real.exp_nonneg _) (hZ_pos t).le) ?_
        hS0 hD0 hs_bd hd_bd
      simp only [p, ← Finset.sum_div, Z, div_self (hZ_pos t).ne']
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.Icc (0 : ℝ) 1) (fun t _ ↦ (hF_deriv t).differentiableAt)
      (fun t _ ↦ by rw [(hF_deriv t).deriv]; exact hF'_bd t)
      (convex_Icc 0 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    have hF10 : F 1 - F 0 = ‖w‖ ^ 2 := by
      have hF1 : F 1 = ∑ i : ι, lseWeight μ f i θ * s i :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [p, E_i, Z, a, d, one_mul, add_sub_cancel, lseWeight_def]
      have hF0 : F 0 = ∑ i : ι, lseWeight μ f i θ' * s i :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [p, E_i, Z, a, d, zero_mul, add_zero, lseWeight_def]
      rw [hF1, hF0, ← Finset.sum_sub_distrib, ← real_inner_self_eq_norm_sq w]
      simp only [w, s, sum_inner, real_inner_smul_left, ← sub_mul]
    rw [hF10, Real.norm_of_nonneg (sq_nonneg ‖w‖), sub_zero, Real.norm_of_nonneg zero_le_one,
      mul_one] at hmvt
    have hmul : ‖w‖ * ‖w‖ ≤ ((M * maxParam ℓ / μ) * ‖θ - θ'‖) * ‖w‖ := by
      calc
        ‖w‖ * ‖w‖ = ‖w‖ ^ 2 := (sq ‖w‖).symm
        _ ≤ (1 / μ) * (S * D) := hmvt
        _ = ((M * maxParam ℓ / μ) * ‖θ - θ'‖) * ‖w‖ := by simp only [S, D]; ring
    exact le_of_mul_le_mul_right hmul hwpos

/-- Smoothness of log-sum-exp smoothing: if `0 < μ` and each `Ltilde i` is `(ℓ i)`-Lipschitz and
`(ζ i)`-smooth with gradient `gL i`, then `gMu μ Ltilde` is
`(maxParam ℓ ^ 2 / μ + maxParam ζ)`-smooth with gradient `gMuGrad μ Ltilde gL`. -/
theorem lem_lse_smoothness {μ : ℝ} {ℓ ζ : ι → ℝ} {Ltilde : ι → E → ℝ} {gL : ι → E → E}
    (hμ : 0 < μ) (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) :
    IsZetaSmooth (maxParam ℓ ^ 2 / μ + maxParam ζ) (gMu μ Ltilde) (gMuGrad μ Ltilde gL) := by
  have hℓ0 : 0 ≤ maxParam ℓ := maxParam_nonneg fun i ↦ (hℓ i).nonneg
  have hζ0 : 0 ≤ maxParam ζ := maxParam_nonneg fun i ↦ (hζ i).nonneg
  refine ⟨by positivity, fun θ ↦ hasFDerivAt_gMu hμ.ne' fun i ↦ (hζ i).hasFDerivAt θ,
    fun θ θ' ↦ ?_⟩
  have hdecomp : gMuGrad μ Ltilde gL θ - gMuGrad μ Ltilde gL θ' =
      (∑ i : ι, (lseWeight μ Ltilde i θ - lseWeight μ Ltilde i θ') • gL i θ) +
        (∑ i : ι, lseWeight μ Ltilde i θ' • (gL i θ - gL i θ')) := by
    simp only [gMuGrad_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      sub_smul, smul_sub, sub_add_sub_cancel]
  have hterm1 :
      ‖∑ i : ι, (lseWeight μ Ltilde i θ - lseWeight μ Ltilde i θ') • gL i θ‖ ≤
        (maxParam ℓ ^ 2 / μ) * ‖θ - θ'‖ := by
    simpa only [sq] using norm_sum_lseWeight_sub_smul_le hμ hℓ hℓ0
      (fun i ↦ ((hℓ i).norm_grad_le ((hζ i).hasFDerivAt θ)).trans (le_maxParam ℓ i)) θ θ'
  have hterm2 :
      ‖∑ i : ι, lseWeight μ Ltilde i θ' • (gL i θ - gL i θ')‖ ≤ maxParam ζ * ‖θ - θ'‖ := by
    calc
      ‖∑ i : ι, lseWeight μ Ltilde i θ' • (gL i θ - gL i θ')‖ ≤
          ∑ i : ι, ‖lseWeight μ Ltilde i θ' • (gL i θ - gL i θ')‖ := norm_sum_le _ _
      _ = ∑ i : ι, lseWeight μ Ltilde i θ' * ‖gL i θ - gL i θ'‖ :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (lseWeight_nonneg μ Ltilde i θ')]
      _ ≤ ∑ i : ι, lseWeight μ Ltilde i θ' * (maxParam ζ * ‖θ - θ'‖) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (((hζ i).lipschitz θ θ').trans
              (mul_le_mul_of_nonneg_right (le_maxParam ζ i) (norm_nonneg _)))
            (lseWeight_nonneg μ Ltilde i θ')
      _ = (∑ i : ι, lseWeight μ Ltilde i θ') * (maxParam ζ * ‖θ - θ'‖) := by rw [← Finset.sum_mul]
      _ = maxParam ζ * ‖θ - θ'‖ := by rw [sum_lseWeight_eq_one, one_mul]
  calc
    ‖gMuGrad μ Ltilde gL θ - gMuGrad μ Ltilde gL θ'‖ ≤
        ‖∑ i : ι, (lseWeight μ Ltilde i θ - lseWeight μ Ltilde i θ') • gL i θ‖ +
          ‖∑ i : ι, lseWeight μ Ltilde i θ' • (gL i θ - gL i θ')‖ :=
      hdecomp ▸ norm_add_le _ _
    _ ≤ (maxParam ℓ ^ 2 / μ) * ‖θ - θ'‖ + maxParam ζ * ‖θ - θ'‖ := add_le_add hterm1 hterm2
    _ = (maxParam ℓ ^ 2 / μ + maxParam ζ) * ‖θ - θ'‖ := by ring

end Calculus
end LseSmoothness

/-! ### Aggregation weights, partial gradients of `h_{λ,τ}`, and joint smoothness -/

section SaddleSmoothness

section AggWeights
variable {E : Type*} {ι : Type*} [Fintype ι]

/-- Gradient aggregation weight
`w_i(θ, θ') = exp((Ltilde_i(θ') - Ltilde_i(θ)) / τ) / ∑_j exp((Ltilde_j(θ') - Ltilde_j(θ)) / τ)`,
expressed on the canonical carrier `Finset.softmax`. -/
noncomputable def aggWeight (τ : ℝ) (Ltilde : ι → E → ℝ) (i : ι) (θ θ' : E) : ℝ :=
  Finset.univ.softmax (fun j : ι ↦ (Ltilde j θ' - Ltilde j θ) / τ) i
/-- Definitional equality for `aggWeight`. -/
theorem aggWeight_def (τ : ℝ) (Ltilde : ι → E → ℝ) (i : ι) (θ θ' : E) :
    aggWeight τ Ltilde i θ θ' =
      Real.exp ((Ltilde i θ' - Ltilde i θ) / τ) /
        ∑ j : ι, Real.exp ((Ltilde j θ' - Ltilde j θ) / τ) := rfl
/-- Evaluation of `aggWeight`. -/
theorem aggWeight_apply (τ : ℝ) (Ltilde : ι → E → ℝ) (i : ι) (θ θ' : E) :
    aggWeight τ Ltilde i θ θ' =
      Real.exp ((Ltilde i θ' - Ltilde i θ) / τ) /
        ∑ j : ι, Real.exp ((Ltilde j θ' - Ltilde j θ) / τ) := rfl
/-- Representation of `aggWeight` as `lseWeight` in the second argument `θ'`. -/
theorem aggWeight_eq_lseWeight_right (τ : ℝ) (Ltilde : ι → E → ℝ) (i : ι) (θ θ' : E) :
    aggWeight τ Ltilde i θ θ' = lseWeight τ (fun j x ↦ Ltilde j x - Ltilde j θ) i θ' := rfl
/-- Representation of `aggWeight` as `lseWeight` in the first argument `θ`. -/
theorem aggWeight_eq_lseWeight_left (τ : ℝ) (Ltilde : ι → E → ℝ) (i : ι) (θ θ' : E) :
    aggWeight τ Ltilde i θ θ' = lseWeight τ (fun j x ↦ Ltilde j θ' - Ltilde j x) i θ := rfl
/-- Along the diagonal `θ' = θ`, `aggWeight τ Ltilde i θ θ = 1 / |ι|`. -/
@[simp, grind =] theorem aggWeight_self (τ : ℝ) (Ltilde : ι → E → ℝ) (i : ι) (θ : E) :
    aggWeight τ Ltilde i θ θ = 1 / (Fintype.card ι : ℝ) := by simp [aggWeight_def]

variable [Nonempty ι]

/-- Strict positivity of `aggWeight τ Ltilde i θ θ'`. -/
theorem aggWeight_pos (τ : ℝ) (Ltilde : ι → E → ℝ) (i : ι) (θ θ' : E) :
    0 < aggWeight τ Ltilde i θ θ' :=
  lseWeight_pos τ (fun j x ↦ Ltilde j x - Ltilde j θ) i θ'
/-- Nonnegativity of `aggWeight τ Ltilde i θ θ'`. -/
theorem aggWeight_nonneg (τ : ℝ) (Ltilde : ι → E → ℝ) (i : ι) (θ θ' : E) :
    0 ≤ aggWeight τ Ltilde i θ θ' := (aggWeight_pos τ Ltilde i θ θ').le
/-- The aggregation weights `aggWeight τ Ltilde i θ θ'` sum to `1` over `i : ι`. -/
@[simp] theorem sum_aggWeight_eq_one (τ : ℝ) (Ltilde : ι → E → ℝ) (θ θ' : E) :
    (∑ i : ι, aggWeight τ Ltilde i θ θ') = 1 :=
  sum_lseWeight_eq_one τ (fun j x ↦ Ltilde j x - Ltilde j θ) θ'

/-- Joint smoothness parameter `max_i ℓ_i^2 / τ + max_i ζ_i + λ` for `h_{λ,τ}`. -/
noncomputable def smoothnessParamH (lam τ : ℝ) (ℓ ζ : ι → ℝ) : ℝ :=
  maxParam ℓ ^ 2 / τ + maxParam ζ + lam
/-- Definitional equality for `smoothnessParamH`. -/
theorem smoothnessParamH_def (lam τ : ℝ) (ℓ ζ : ι → ℝ) :
    smoothnessParamH lam τ ℓ ζ = maxParam ℓ ^ 2 / τ + maxParam ζ + lam := rfl
/-- Evaluation of `smoothnessParamH`. -/
@[simp, grind =] theorem smoothnessParamH_apply (lam τ : ℝ) (ℓ ζ : ι → ℝ) :
    smoothnessParamH lam τ ℓ ζ = maxParam ℓ ^ 2 / τ + maxParam ζ + lam := rfl

/-- Nonnegativity of `smoothnessParamH lam τ ℓ ζ` when `0 < τ`, `0 ≤ lam`, and `ζ` is
nonnegative. -/
theorem smoothnessParamH_nonneg {lam τ : ℝ} {ℓ ζ : ι → ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    (hζ : ∀ i : ι, 0 ≤ ζ i) : 0 ≤ smoothnessParamH lam τ ℓ ζ := by
  have hζ0 : 0 ≤ maxParam ζ := maxParam_nonneg hζ
  unfold smoothnessParamH; positivity

end AggWeights

section PartialGradients
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- Partial gradient `∇_{θ'} h_{λ,τ}(θ, θ') = ∑_i w_i(θ, θ') ∇Ltilde_i(θ') + λ (θ' - θ)`. -/
noncomputable def gradThetaPrimeH (lam τ : ℝ) (Ltilde : ι → E → ℝ) (gL : ι → E → E)
    (θ θ' : E) : E :=
  ∑ i : ι, aggWeight τ Ltilde i θ θ' • gL i θ' + lam • (θ' - θ)
/-- Definitional equality for `gradThetaPrimeH`. -/
theorem gradThetaPrimeH_def (lam τ : ℝ) (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ θ' : E) :
    gradThetaPrimeH lam τ Ltilde gL θ θ' =
      ∑ i : ι, aggWeight τ Ltilde i θ θ' • gL i θ' + lam • (θ' - θ) := rfl
/-- Evaluation of `gradThetaPrimeH`. -/
@[simp, grind =] theorem gradThetaPrimeH_apply
    (lam τ : ℝ) (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ θ' : E) :
    gradThetaPrimeH lam τ Ltilde gL θ θ' =
      ∑ i : ι, aggWeight τ Ltilde i θ θ' • gL i θ' + lam • (θ' - θ) := rfl

/-- Partial gradient `∇_θ h_{λ,τ}(θ, θ') = - ∑_i w_i(θ, θ') ∇Ltilde_i(θ) + λ (θ - θ')`. -/
noncomputable def gradThetaH (lam τ : ℝ) (Ltilde : ι → E → ℝ) (gL : ι → E → E)
    (θ θ' : E) : E :=
  -∑ i : ι, aggWeight τ Ltilde i θ θ' • gL i θ + lam • (θ - θ')
/-- Definitional equality for `gradThetaH`. -/
theorem gradThetaH_def (lam τ : ℝ) (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ θ' : E) :
    gradThetaH lam τ Ltilde gL θ θ' =
      -∑ i : ι, aggWeight τ Ltilde i θ θ' • gL i θ + lam • (θ - θ') := rfl
/-- Evaluation of `gradThetaH`. -/
@[simp, grind =] theorem gradThetaH_apply
    (lam τ : ℝ) (Ltilde : ι → E → ℝ) (gL : ι → E → E) (θ θ' : E) :
    gradThetaH lam τ Ltilde gL θ θ' =
      -∑ i : ι, aggWeight τ Ltilde i θ θ' • gL i θ + lam • (θ - θ') := rfl

private lemma hasFDerivAt_half_mul_norm_sub_sq_right (lam : ℝ) (θ θ' : E) :
    HasFDerivAt (fun x : E ↦ (lam / 2) * ‖θ - x‖ ^ 2)
      (innerSL ℝ (lam • (θ' - θ))) θ' := by
  have hsub : HasFDerivAt (fun x : E ↦ x - θ) (ContinuousLinearMap.id ℝ E) θ' :=
    (hasFDerivAt_id θ').sub_const θ
  have hsq : HasFDerivAt (fun x : E ↦ ‖x - θ‖ ^ 2) (2 • innerSL ℝ (θ' - θ)) θ' := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      ((hasStrictFDerivAt_norm_sq (θ' - θ)).hasFDerivAt).comp θ' hsub
  have hmul := hsq.const_mul (lam / 2)
  have hfun : (fun x : E ↦ (lam / 2) * ‖θ - x‖ ^ 2) = (fun x : E ↦ (lam / 2) * ‖x - θ‖ ^ 2) :=
    funext fun x ↦ by rw [norm_sub_rev]
  rw [hfun]
  refine hmul.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  ring

private lemma hasFDerivAt_half_mul_norm_sub_sq_left (lam : ℝ) (θ θ' : E) :
    HasFDerivAt (fun x : E ↦ (lam / 2) * ‖x - θ'‖ ^ 2)
      (innerSL ℝ (lam • (θ - θ'))) θ := by
  have h := hasFDerivAt_half_mul_norm_sub_sq_right lam θ' θ
  have hfun : (fun x : E ↦ (lam / 2) * ‖x - θ'‖ ^ 2) = (fun x : E ↦ (lam / 2) * ‖θ' - x‖ ^ 2) :=
    funext fun x ↦ by rw [norm_sub_rev]
  rwa [hfun]

variable [Nonempty ι]

/-- Fréchet derivative of `θ' ↦ h_{λ,τ}(θ, θ')` with respect to the inner variable `θ'`. -/
theorem hasFDerivAt_hLambdaTau_thetaPrime {lam τ : ℝ} {Ltilde : ι → E → ℝ}
    {gL : ι → E → E} {θ θ' : E} (hτ : τ ≠ 0)
    (hd : ∀ i : ι, HasFDerivAt (Ltilde i) (innerSL ℝ (gL i θ')) θ') :
    HasFDerivAt (fun x : E ↦ hLambdaTau lam τ Ltilde θ x)
      (innerSL ℝ (gradThetaPrimeH lam τ Ltilde gL θ θ')) θ' := by
  have hg := hasFDerivAt_gMu (Ltilde := fun j x ↦ Ltilde j x - Ltilde j θ)
    (gL := gL) hτ (fun i ↦ (hd i).sub_const (Ltilde i θ))
  have hq := hasFDerivAt_half_mul_norm_sub_sq_right lam θ θ'
  have hadd : HasFDerivAt (fun x : E ↦ hLambdaTau lam τ Ltilde θ x)
      (innerSL ℝ (gMuGrad τ (fun j x ↦ Ltilde j x - Ltilde j θ) gL θ') +
        innerSL ℝ (lam • (θ' - θ))) θ' := hg.add hq
  simpa only [gradThetaPrimeH_def, gMuGrad_def, aggWeight_eq_lseWeight_right, map_add] using hadd

/-- Fréchet derivative of `θ ↦ h_{λ,τ}(θ, θ')` with respect to the outer variable `θ`. -/
theorem hasFDerivAt_hLambdaTau_theta {lam τ : ℝ} {Ltilde : ι → E → ℝ}
    {gL : ι → E → E} {θ θ' : E} (hτ : τ ≠ 0)
    (hd : ∀ i : ι, HasFDerivAt (Ltilde i) (innerSL ℝ (gL i θ)) θ) :
    HasFDerivAt (fun x : E ↦ hLambdaTau lam τ Ltilde x θ')
      (innerSL ℝ (gradThetaH lam τ Ltilde gL θ θ')) θ := by
  have hg := hasFDerivAt_gMu (Ltilde := fun j x ↦ Ltilde j θ' - Ltilde j x)
    (gL := fun i x ↦ -gL i x) hτ
    (fun i ↦ by simpa only [map_neg] using (hd i).const_sub (Ltilde i θ'))
  have hq := hasFDerivAt_half_mul_norm_sub_sq_left lam θ θ'
  have hneg : gMuGrad τ (fun j x ↦ Ltilde j θ' - Ltilde j x) (fun i x ↦ -gL i x) θ =
      -∑ i : ι, aggWeight τ Ltilde i θ θ' • gL i θ := by
    simp only [gMuGrad_def, aggWeight_eq_lseWeight_left, smul_neg, Finset.sum_neg_distrib]
  rw [hneg] at hg
  have hadd : HasFDerivAt (fun x : E ↦ hLambdaTau lam τ Ltilde x θ')
      (innerSL ℝ (-∑ i : ι, aggWeight τ Ltilde i θ θ' • gL i θ) +
        innerSL ℝ (lam • (θ - θ'))) θ := hg.add hq
  simpa only [gradThetaH_def, map_add] using hadd

/-- Smoothness of `θ' ↦ h_{λ,τ}(θ, θ')` with constant `smoothnessParamH lam τ ℓ ζ`. -/
theorem isZetaSmooth_hLambdaTau_thetaPrime {lam τ : ℝ} {ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ : E) :
    IsZetaSmooth (smoothnessParamH lam τ ℓ ζ)
      (fun θ' : E ↦ hLambdaTau lam τ Ltilde θ θ')
      (fun θ' : E ↦ gradThetaPrimeH lam τ Ltilde gL θ θ') := by
  have hlse : IsZetaSmooth (maxParam ℓ ^ 2 / τ + maxParam ζ)
      (gMu τ fun j x ↦ Ltilde j x - Ltilde j θ)
      (gMuGrad τ (fun j x ↦ Ltilde j x - Ltilde j θ) gL) :=
    lem_lse_smoothness hτ (fun i ↦ (hℓ i).sub_const (Ltilde i θ))
      (fun i ↦ (hζ i).sub_const (Ltilde i θ))
  refine ⟨smoothnessParamH_nonneg hτ hlam fun i ↦ (hζ i).nonneg,
    fun θ' ↦ hasFDerivAt_hLambdaTau_thetaPrime hτ.ne' fun i ↦ (hζ i).hasFDerivAt θ',
    fun θ'₁ θ'₂ ↦ ?_⟩
  have hsplit : gradThetaPrimeH lam τ Ltilde gL θ θ'₁ -
      gradThetaPrimeH lam τ Ltilde gL θ θ'₂ =
      (gMuGrad τ (fun j x ↦ Ltilde j x - Ltilde j θ) gL θ'₁ -
        gMuGrad τ (fun j x ↦ Ltilde j x - Ltilde j θ) gL θ'₂) + lam • (θ'₁ - θ'₂) := by
    simp only [gradThetaPrimeH_def, gMuGrad_def, aggWeight_eq_lseWeight_right, smul_sub]; abel
  have htri : ‖gradThetaPrimeH lam τ Ltilde gL θ θ'₁ -
      gradThetaPrimeH lam τ Ltilde gL θ θ'₂‖ ≤
      ‖gMuGrad τ (fun j x ↦ Ltilde j x - Ltilde j θ) gL θ'₁ -
        gMuGrad τ (fun j x ↦ Ltilde j x - Ltilde j θ) gL θ'₂‖ +
          ‖lam • (θ'₁ - θ'₂)‖ := hsplit ▸ norm_add_le _ _
  have h1 := hlse.lipschitz θ'₁ θ'₂
  rw [norm_smul, Real.norm_of_nonneg hlam] at htri
  unfold smoothnessParamH; linarith

/-- Smoothness of `θ ↦ h_{λ,τ}(θ, θ')` with constant `smoothnessParamH lam τ ℓ ζ`. -/
theorem isZetaSmooth_hLambdaTau_theta {lam τ : ℝ} {ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ' : E) :
    IsZetaSmooth (smoothnessParamH lam τ ℓ ζ)
      (fun θ : E ↦ hLambdaTau lam τ Ltilde θ θ')
      (fun θ : E ↦ gradThetaH lam τ Ltilde gL θ θ') := by
  have hlse : IsZetaSmooth (maxParam ℓ ^ 2 / τ + maxParam ζ)
      (gMu τ fun j x ↦ Ltilde j θ' - Ltilde j x)
      (gMuGrad τ (fun j x ↦ Ltilde j θ' - Ltilde j x) fun i x ↦ -gL i x) :=
    lem_lse_smoothness hτ (fun i ↦ (hℓ i).const_sub (Ltilde i θ'))
      (fun i ↦ (hζ i).const_sub (Ltilde i θ'))
  refine ⟨smoothnessParamH_nonneg hτ hlam fun i ↦ (hζ i).nonneg,
    fun θ ↦ hasFDerivAt_hLambdaTau_theta hτ.ne' fun i ↦ (hζ i).hasFDerivAt θ,
    fun θ₁ θ₂ ↦ ?_⟩
  have hsplit : gradThetaH lam τ Ltilde gL θ₁ θ' -
      gradThetaH lam τ Ltilde gL θ₂ θ' =
      (gMuGrad τ (fun j x ↦ Ltilde j θ' - Ltilde j x) (fun i x ↦ -gL i x) θ₁ -
        gMuGrad τ (fun j x ↦ Ltilde j θ' - Ltilde j x) (fun i x ↦ -gL i x) θ₂) +
          lam • (θ₁ - θ₂) := by
    simp only [gradThetaH_def, gMuGrad_def, aggWeight_eq_lseWeight_left, smul_neg,
      Finset.sum_neg_distrib, smul_sub]; abel
  have htri : ‖gradThetaH lam τ Ltilde gL θ₁ θ' -
      gradThetaH lam τ Ltilde gL θ₂ θ'‖ ≤
      ‖gMuGrad τ (fun j x ↦ Ltilde j θ' - Ltilde j x) (fun i x ↦ -gL i x) θ₁ -
        gMuGrad τ (fun j x ↦ Ltilde j θ' - Ltilde j x) (fun i x ↦ -gL i x) θ₂‖ +
          ‖lam • (θ₁ - θ₂)‖ := hsplit ▸ norm_add_le _ _
  have h1 := hlse.lipschitz θ₁ θ₂
  rw [norm_smul, Real.norm_of_nonneg hlam] at htri
  unfold smoothnessParamH; linarith

/-- Cross-gradient Lipschitz bound for `∇_{θ'} h_{λ,τ}(θ, θ')` as `θ` varies with `θ'` fixed. -/
theorem norm_gradThetaPrimeH_sub_left_le {lam τ : ℝ} {ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ₁ θ₂ θ' : E) :
    ‖gradThetaPrimeH lam τ Ltilde gL θ₁ θ' - gradThetaPrimeH lam τ Ltilde gL θ₂ θ'‖ ≤
      smoothnessParamH lam τ ℓ ζ * ‖θ₁ - θ₂‖ := by
  have hℓ0 : 0 ≤ maxParam ℓ := maxParam_nonneg fun i ↦ (hℓ i).nonneg
  have hζ0 : 0 ≤ maxParam ζ := maxParam_nonneg fun i ↦ (hζ i).nonneg
  have hsplit : gradThetaPrimeH lam τ Ltilde gL θ₁ θ' -
      gradThetaPrimeH lam τ Ltilde gL θ₂ θ' =
      (∑ i : ι, (lseWeight τ (fun j x ↦ Ltilde j θ' - Ltilde j x) i θ₁ -
        lseWeight τ (fun j x ↦ Ltilde j θ' - Ltilde j x) i θ₂) • gL i θ') -
          lam • (θ₁ - θ₂) := by
    simp only [gradThetaPrimeH_def, aggWeight_eq_lseWeight_left, sub_smul,
      Finset.sum_sub_distrib, smul_sub]; abel
  have htri : ‖gradThetaPrimeH lam τ Ltilde gL θ₁ θ' -
      gradThetaPrimeH lam τ Ltilde gL θ₂ θ'‖ ≤
      ‖∑ i : ι, (lseWeight τ (fun j x ↦ Ltilde j θ' - Ltilde j x) i θ₁ -
        lseWeight τ (fun j x ↦ Ltilde j θ' - Ltilde j x) i θ₂) • gL i θ'‖ +
          ‖lam • (θ₁ - θ₂)‖ := hsplit ▸ norm_sub_le _ _
  have h1 := norm_sum_lseWeight_sub_smul_le hτ (fun i ↦ (hℓ i).const_sub (Ltilde i θ')) hℓ0
    (fun i ↦ ((hℓ i).norm_grad_le ((hζ i).hasFDerivAt θ')).trans (le_maxParam ℓ i)) θ₁ θ₂
  rw [← sq] at h1
  rw [norm_smul, Real.norm_of_nonneg hlam] at htri
  unfold smoothnessParamH; nlinarith [norm_nonneg (θ₁ - θ₂)]

/-- Cross-gradient Lipschitz bound for `∇_θ h_{λ,τ}(θ, θ')` as `θ'` varies with `θ` fixed. -/
theorem norm_gradThetaH_sub_right_le {lam τ : ℝ} {ℓ ζ : ι → ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    (hℓ : ∀ i : ι, IsEllLipschitz (ℓ i) (Ltilde i))
    (hζ : ∀ i : ι, IsZetaSmooth (ζ i) (Ltilde i) (gL i)) (θ θ'₁ θ'₂ : E) :
    ‖gradThetaH lam τ Ltilde gL θ θ'₁ - gradThetaH lam τ Ltilde gL θ θ'₂‖ ≤
      smoothnessParamH lam τ ℓ ζ * ‖θ'₁ - θ'₂‖ := by
  have hℓ0 : 0 ≤ maxParam ℓ := maxParam_nonneg fun i ↦ (hℓ i).nonneg
  have hζ0 : 0 ≤ maxParam ζ := maxParam_nonneg fun i ↦ (hζ i).nonneg
  have hsplit : gradThetaH lam τ Ltilde gL θ θ'₁ -
      gradThetaH lam τ Ltilde gL θ θ'₂ =
      -(∑ i : ι, (lseWeight τ (fun j x ↦ Ltilde j x - Ltilde j θ) i θ'₁ -
        lseWeight τ (fun j x ↦ Ltilde j x - Ltilde j θ) i θ'₂) • gL i θ) -
          lam • (θ'₁ - θ'₂) := by
    simp only [gradThetaH_def, aggWeight_eq_lseWeight_right, sub_smul,
      Finset.sum_sub_distrib, smul_sub]; abel
  have htri : ‖gradThetaH lam τ Ltilde gL θ θ'₁ -
      gradThetaH lam τ Ltilde gL θ θ'₂‖ ≤
      ‖∑ i : ι, (lseWeight τ (fun j x ↦ Ltilde j x - Ltilde j θ) i θ'₁ -
        lseWeight τ (fun j x ↦ Ltilde j x - Ltilde j θ) i θ'₂) • gL i θ‖ +
          ‖lam • (θ'₁ - θ'₂)‖ := by
    rw [hsplit]; exact (norm_sub_le _ _).trans (by rw [norm_neg])
  have h1 := norm_sum_lseWeight_sub_smul_le hτ (fun i ↦ (hℓ i).sub_const (Ltilde i θ)) hℓ0
    (fun i ↦ ((hℓ i).norm_grad_le ((hζ i).hasFDerivAt θ)).trans (le_maxParam ℓ i)) θ'₁ θ'₂
  rw [← sq] at h1
  rw [norm_smul, Real.norm_of_nonneg hlam] at htri
  unfold smoothnessParamH; nlinarith [norm_nonneg (θ'₁ - θ'₂)]

/-- First-order Fermat stationarity of the inner minimizer `thetaStar lam τ Ltilde θ`:
`∇_{θ'} h_{λ,τ}(θ, θ^*_{λ,τ}(θ)) = 0`. -/
theorem gradThetaPrimeH_thetaStar_eq_zero [CompleteSpace E] {μ : ι → ℝ} {lam τ : ℝ}
    {Ltilde : ι → E → ℝ} {gL : ι → E → E}
    (hcont : ∀ i : ι, Continuous (Ltilde i))
    (hμ : ∀ i : ι, IsMuWeaklyConvex (μ i) (Ltilde i)) (hτ : 0 < τ) (hlam : maxParam μ < lam)
    (hd : ∀ (i : ι) (θ' : E), HasFDerivAt (Ltilde i) (innerSL ℝ (gL i θ')) θ') (θ : E) :
    gradThetaPrimeH lam τ Ltilde gL θ (thetaStar lam τ Ltilde θ) = 0 := by
  set θStar : E := thetaStar lam τ Ltilde θ
  have hmin : IsMinOn (hLambdaTau lam τ Ltilde θ) Set.univ θStar :=
    isMinOn_thetaStar hcont hμ hτ hlam θ
  have hmax : IsMaxOn (-hLambdaTau lam τ Ltilde θ) Set.univ θStar := fun x hx ↦
    neg_le_neg (hmin hx)
  have hfderiv : HasFDerivAt (-hLambdaTau lam τ Ltilde θ)
      (innerSL ℝ (-gradThetaPrimeH lam τ Ltilde gL θ θStar)) θStar := by
    simpa only [map_neg] using
      (hasFDerivAt_hLambdaTau_thetaPrime hτ.ne' fun i ↦ hd i θStar).neg
  have hvi := Optimization.inner_sub_nonpos_of_isMaxOn convex_univ hmax (mem_univ θStar) hfderiv
  have hle := hvi (θStar - gradThetaPrimeH lam τ Ltilde gL θ θStar) (mem_univ _)
  rw [sub_sub_cancel_left, inner_neg_left, inner_neg_right, neg_neg,
    real_inner_self_eq_norm_sq] at hle
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg (gradThetaPrimeH lam τ Ltilde gL θ θStar)])

end PartialGradients
end SaddleSmoothness

end Papers.arxiv_2609_12599
