module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Püschel, "Metric-Free Riemannian
   Optimization", arXiv:2606.09465v2, https://arxiv.org/abs/2606.09465. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Papers.arxiv_2606_09465.MetricFreeRiemannian

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Metric-Free Riemannian Optimization: Line Search, Step Sizes, and RCG

Formalization of Sections 4.3–4.5 of Jonas Püschel, *Metric-Free Riemannian Optimization*
(`arXiv:2606.09465v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_09465.mfArmijo`, `Papers.arxiv_2606_09465.mfGoldstein`,
  `Papers.arxiv_2606_09465.mfWeakCurvature`, `Papers.arxiv_2606_09465.mfStrongCurvature`,
  `Papers.arxiv_2606_09465.strongRiemArmijo_iff_mfArmijo`,
  `Papers.arxiv_2606_09465.strongRiemGoldstein_iff_mfGoldstein`,
  `Papers.arxiv_2606_09465.strongRiemWeakCurvature_iff_mfWeakCurvature`,
  `Papers.arxiv_2606_09465.strongRiemStrongCurvature_iff_mfStrongCurvature`,
  `Papers.arxiv_2606_09465.satisfiesWeakWolfe_retraction_iff`,
  `Papers.arxiv_2606_09465.satisfiesStrongWolfe_retraction_iff`: strong-Hilbert,
  finite-dimensional, Euclidean, and metric-free line-search conditions and Wolfe bridges.
* `Papers.arxiv_2606_09465.strongRiemPolyakStepSize_eq_strongMfPolyakStepSize`,
  `Papers.arxiv_2606_09465.strongRiemBBLong_eq_strongMfBBLong`,
  `Papers.arxiv_2606_09465.strongRiemBBShort_eq_strongMfBBShort`,
  `Papers.arxiv_2606_09465.strongRiemSlope_eq_mfSlope`,
  `Papers.arxiv_2606_09465.deriv_retraction_line_eq_mfSlope`: Polyak, Barzilai–Borwein
  long/short, and backtracking slope equivalences.
* `Papers.arxiv_2606_09465.rcgDirection`,
  `Papers.arxiv_2606_09465.riemHS_strongMgradient_eq_mfHS`,
  `Papers.arxiv_2606_09465.riemFR_strongMgradient_eq_mfFR`,
  `Papers.arxiv_2606_09465.riemPRP_strongMgradient_eq_mfPRP`,
  `Papers.arxiv_2606_09465.riemDY_strongMgradient_eq_mfDY`,
  `Papers.arxiv_2606_09465.hybridCGParam_strongMgradient_eq_mf`,
  `Papers.arxiv_2606_09465.hybridCGParam_riem_eq_mf`: RCG search direction and metric-free
  equivalences for HS, FR, PRP, DY, and hybrid parameters.

## Source correspondence

Source: `arXiv:2606.09465v2`, Sections 4.3–4.5.
* Section 4.3: Armijo (Equations (18a)–(18c)), Goldstein (Equations (19a)–(19c)),
  differentiated-retraction slope (Equation (20)), weak curvature (Equations (21a)–(21c)), and
  strong curvature (Equations (22a)–(22c), where the printed display omits the left-hand absolute
  value bars; see `printedStrongCurvature_erratum` and `mfStrongCurvature_iff_weak_and_printed`).
* Section 4.4: Polyak (Equations (23a)–(23c)); Barzilai–Borwein (Equations (24a)–(24c), where
  Equation (24b) prints `‖grad f(x_k)‖²_{x_{k-1}}` instead of `‖grad f(x_{k-1})‖²_{x_{k-1}}` and
  Equation (24c) omits parentheses after `α_{k-1}`; see `bb_errata_counterexamples`); and
  backtracking slopes (Equations (25a)–(25c)).
* Section 4.5: `rcgDirection`, Hestenes–Stiefel (Equations (26a)–(26c): `eucHS`, `riemHS`, `mfHS`),
  Fletcher–Reeves (Equations (27a)–(27c): `eucFR`, `riemFR`, `mfFR`), Polak–Ribière–Polyak
  (Equations (28a)–(28c): `eucPRP`, `riemPRP`, `mfPRP`), Dai–Yuan (Equations (29a)–(29c): `eucDY`,
  `riemDY`, `mfDY`), and hybrid (Equation (30): `hybridCGParam`). In `arXiv:2606.09465v2`,
  Equations (27a)–(27c) and (29a)–(29c) already print the standard non-inverted ratios; auxiliary
  inverted/previous-gradient variants (`eucPrintedFR`, `riemPrintedFR`, `mfPrintedFR`,
  `eucPrintedDY`, `riemPrintedDY`, `mfPrintedDY`, and `printedFR_DY_erratum`) are also formalized
  for comparison with the inverted Fletcher–Reeves ratio in Section 3 (Algorithms 1–2).
-/

public section
noncomputable section
open Bundle Manifold Optimization TauCeti TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace Papers.arxiv_2606_09465

section EuclideanHelpers
private lemma euc_step_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x d : E) (α : ℝ) :
    Retraction.euclidean E x (α • (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) =
      x + α • d := by
  rw [Retraction.euclidean_apply, map_smul, ContinuousLinearEquiv.apply_symm_apply]
private lemma mvfderiv_euc_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (y : E) (w : TangentSpace 𝓘(ℝ, E) y) : mvfderiv 𝓘(ℝ, E) f y w =
      fderiv ℝ f y (NormedSpace.fromTangentSpace (𝕜 := ℝ) y w) := by
  rw [mvfderiv_eq_fderiv]; rfl
private lemma gradient_real_eq {f : ℝ → ℝ} {t d : ℝ} (h : HasDerivAt f d t) :
    gradient f t = d := by
  have h1 : inner ℝ (gradient f t) (1 : ℝ) = fderiv ℝ f t (1 : ℝ) := inner_gradient_left
  rw [h.hasFDerivAt.fderiv] at h1; simpa using h1
section InnerHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma inner_ts_eq (y : E) (u v : TangentSpace 𝓘(ℝ, E) y) : inner ℝ u v =
    inner ℝ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y u)
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) y v) := rfl
private lemma inner_strongMgrad_euc [CompleteSpace E] (f : E → ℝ) (y : E)
    (w : TangentSpace 𝓘(ℝ, E) y) : inner ℝ (strongMgradient 𝓘(ℝ, E) f y) w =
      inner ℝ (gradient f y) (NormedSpace.fromTangentSpace (𝕜 := ℝ) y w) := by
  rw [inner_ts_eq, fromTangentSpace_strongMgradient_eq_gradient]
private lemma norm_strongMgrad_euc [CompleteSpace E] (f : E → ℝ) (y : E) :
    ‖strongMgradient 𝓘(ℝ, E) f y‖ = ‖gradient f y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_strongMgrad_euc,
    fromTangentSpace_strongMgradient_eq_gradient]
private lemma inner_mgrad_euc [CompleteSpace E] [FiniteDimensional ℝ E] (f : E → ℝ) (y : E)
    (w : TangentSpace 𝓘(ℝ, E) y) : inner ℝ (mgradient 𝓘(ℝ, E) f y) w =
      inner ℝ (gradient f y) (NormedSpace.fromTangentSpace (𝕜 := ℝ) y w) := by
  rw [← strongMgradient_eq_mgradient, inner_strongMgrad_euc]
private lemma norm_mgrad_euc [CompleteSpace E] [FiniteDimensional ℝ E] (f : E → ℝ) (y : E) :
    ‖mgradient 𝓘(ℝ, E) f y‖ = ‖gradient f y‖ := by
  rw [← strongMgradient_eq_mgradient, norm_strongMgrad_euc]
end InnerHelpers
end EuclideanHelpers

/-! ### 1. Line Search Conditions -/

section LineSearchConditions
section EuclideanLineSearch
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Euclidean Armijo sufficient-decrease condition. -/
def eucArmijo (f : E → ℝ) (c₁ α : ℝ) (x d : E) : Prop :=
  f (x + α • d) ≤ f x + c₁ * α * inner ℝ (gradient f x) d
/-- Characterization of `eucArmijo`. -/
@[simp, grind =] theorem eucArmijo_iff (f : E → ℝ) (c₁ α : ℝ) (x d : E) :
    eucArmijo f c₁ α x d ↔ f (x + α • d) ≤ f x + c₁ * α * inner ℝ (gradient f x) d := by rfl
/-- Fréchet-derivative characterization of `eucArmijo`. -/
theorem eucArmijo_iff_fderiv (f : E → ℝ) (c₁ α : ℝ) (x d : E) :
    eucArmijo f c₁ α x d ↔ f (x + α • d) ≤ f x + c₁ * α * fderiv ℝ f x d := by
  rw [eucArmijo_iff, inner_gradient_left]
/-- Euclidean Goldstein lower-bound condition. -/
def eucGoldstein (f : E → ℝ) (c₁ α : ℝ) (x d : E) : Prop :=
  f x + (1 - c₁) * α * inner ℝ (gradient f x) d ≤ f (x + α • d)
/-- Characterization of `eucGoldstein`. -/
@[simp, grind =] theorem eucGoldstein_iff (f : E → ℝ) (c₁ α : ℝ) (x d : E) :
    eucGoldstein f c₁ α x d ↔
      f x + (1 - c₁) * α * inner ℝ (gradient f x) d ≤ f (x + α • d) := by rfl
/-- Fréchet-derivative characterization of `eucGoldstein`. -/
theorem eucGoldstein_iff_fderiv (f : E → ℝ) (c₁ α : ℝ) (x d : E) :
    eucGoldstein f c₁ α x d ↔ f x + (1 - c₁) * α * fderiv ℝ f x d ≤ f (x + α • d) := by
  rw [eucGoldstein_iff, inner_gradient_left]
/-- Euclidean weak curvature condition. -/
def eucWeakCurvature (f : E → ℝ) (c₂ α : ℝ) (x d : E) : Prop :=
  c₂ * inner ℝ (gradient f x) d ≤ inner ℝ (gradient f (x + α • d)) d
/-- Characterization of `eucWeakCurvature`. -/
@[simp, grind =] theorem eucWeakCurvature_iff (f : E → ℝ) (c₂ α : ℝ) (x d : E) :
    eucWeakCurvature f c₂ α x d ↔
      c₂ * inner ℝ (gradient f x) d ≤ inner ℝ (gradient f (x + α • d)) d := by rfl
/-- Fréchet-derivative characterization of `eucWeakCurvature`. -/
theorem eucWeakCurvature_iff_fderiv (f : E → ℝ) (c₂ α : ℝ) (x d : E) :
    eucWeakCurvature f c₂ α x d ↔ c₂ * fderiv ℝ f x d ≤ fderiv ℝ f (x + α • d) d := by
  rw [eucWeakCurvature_iff, inner_gradient_left, inner_gradient_left]
/-- Standard Euclidean strong curvature condition `|⟪∇f(x + α d), d⟫| ≤ c₂ |⟪∇f(x), d⟫|`. -/
def eucStrongCurvature (f : E → ℝ) (c₂ α : ℝ) (x d : E) : Prop :=
  |inner ℝ (gradient f (x + α • d)) d| ≤ c₂ * |inner ℝ (gradient f x) d|
/-- Characterization of `eucStrongCurvature`. -/
@[simp, grind =] theorem eucStrongCurvature_iff (f : E → ℝ) (c₂ α : ℝ) (x d : E) :
    eucStrongCurvature f c₂ α x d ↔
      |inner ℝ (gradient f (x + α • d)) d| ≤ c₂ * |inner ℝ (gradient f x) d| := by rfl
/-- Fréchet-derivative characterization of `eucStrongCurvature`. -/
theorem eucStrongCurvature_iff_fderiv (f : E → ℝ) (c₂ α : ℝ) (x d : E) :
    eucStrongCurvature f c₂ α x d ↔ |fderiv ℝ f (x + α • d) d| ≤ c₂ * |fderiv ℝ f x d| := by
  rw [eucStrongCurvature_iff, inner_gradient_left, inner_gradient_left]
/-- One-sided Euclidean strong curvature inequality omitting the left-hand absolute value. -/
def eucPrintedStrongCurvature (f : E → ℝ) (c₂ α : ℝ) (x d : E) : Prop :=
  inner ℝ (gradient f (x + α • d)) d ≤ c₂ * |inner ℝ (gradient f x) d|
/-- Characterization of `eucPrintedStrongCurvature`. -/
@[simp, grind =] theorem eucPrintedStrongCurvature_iff (f : E → ℝ) (c₂ α : ℝ) (x d : E) :
    eucPrintedStrongCurvature f c₂ α x d ↔
      inner ℝ (gradient f (x + α • d)) d ≤ c₂ * |inner ℝ (gradient f x) d| := by rfl
/-- Fréchet-derivative characterization of `eucPrintedStrongCurvature`. -/
theorem eucPrintedStrongCurvature_iff_fderiv (f : E → ℝ) (c₂ α : ℝ) (x d : E) :
    eucPrintedStrongCurvature f c₂ α x d ↔ fderiv ℝ f (x + α • d) d ≤ c₂ * |fderiv ℝ f x d| := by
  rw [eucPrintedStrongCurvature_iff, inner_gradient_left, inner_gradient_left]
end EuclideanLineSearch

section ManifoldLineSearch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
/-- Metric-free Armijo condition along a retraction. -/
def mfArmijo (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ) (x : M) (d : TangentSpace I x) : Prop :=
  f (R x (α • d)) ≤ f x + c₁ * α * mvfderiv I f x d
/-- Characterization of `mfArmijo`. -/
@[simp, grind =] theorem mfArmijo_iff (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ) (x : M)
    (d : TangentSpace I x) :
    mfArmijo I f R c₁ α x d ↔ f (R x (α • d)) ≤ f x + c₁ * α * mvfderiv I f x d := by rfl
/-- Metric-free Goldstein condition along a retraction. -/
def mfGoldstein (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ) (x : M) (d : TangentSpace I x) :
    Prop := f x + (1 - c₁) * α * mvfderiv I f x d ≤ f (R x (α • d))
/-- Characterization of `mfGoldstein`. -/
@[simp, grind =] theorem mfGoldstein_iff (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ) (x : M)
    (d : TangentSpace I x) :
    mfGoldstein I f R c₁ α x d ↔ f x + (1 - c₁) * α * mvfderiv I f x d ≤ f (R x (α • d)) := by rfl
/-- Metric-free weak curvature condition with respect to a vector transport. -/
def mfWeakCurvature (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (c₂ α : ℝ)
    (x : M) (d : TangentSpace I x) : Prop :=
  c₂ * mvfderiv I f x d ≤ mvfderiv I f (R x (α • d)) (T x (α • d) d)
/-- Characterization of `mfWeakCurvature`. -/
@[simp, grind =] theorem mfWeakCurvature_iff (f : M → ℝ) {R : Retraction I M}
    (T : VectorTransport R) (c₂ α : ℝ) (x : M) (d : TangentSpace I x) :
    mfWeakCurvature I f T c₂ α x d ↔
      c₂ * mvfderiv I f x d ≤ mvfderiv I f (R x (α • d)) (T x (α • d) d) := by rfl
/-- Standard metric-free strong curvature condition. -/
def mfStrongCurvature (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (c₂ α : ℝ)
    (x : M) (d : TangentSpace I x) : Prop :=
  |mvfderiv I f (R x (α • d)) (T x (α • d) d)| ≤ c₂ * |mvfderiv I f x d|
/-- Characterization of `mfStrongCurvature`. -/
@[simp, grind =] theorem mfStrongCurvature_iff (f : M → ℝ) {R : Retraction I M}
    (T : VectorTransport R) (c₂ α : ℝ) (x : M) (d : TangentSpace I x) :
    mfStrongCurvature I f T c₂ α x d ↔
      |mvfderiv I f (R x (α • d)) (T x (α • d) d)| ≤ c₂ * |mvfderiv I f x d| := by rfl
/-- One-sided metric-free strong curvature inequality omitting the left-hand absolute value. -/
def mfPrintedStrongCurvature (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (c₂ α : ℝ)
    (x : M) (d : TangentSpace I x) : Prop :=
  mvfderiv I f (R x (α • d)) (T x (α • d) d) ≤ c₂ * |mvfderiv I f x d|
/-- Characterization of `mfPrintedStrongCurvature`. -/
@[simp, grind =] theorem mfPrintedStrongCurvature_iff (f : M → ℝ) {R : Retraction I M}
    (T : VectorTransport R) (c₂ α : ℝ) (x : M) (d : TangentSpace I x) :
    mfPrintedStrongCurvature I f T c₂ α x d ↔
      mvfderiv I f (R x (α • d)) (T x (α • d) d) ≤ c₂ * |mvfderiv I f x d| := by rfl
/-- For nonpositive initial directional derivative, `mfStrongCurvature` splits into weak and
one-sided upper curvature bounds. -/
theorem mfStrongCurvature_iff_weak_and_printed {f : M → ℝ} {R : Retraction I M}
    {T : VectorTransport R} {c₂ α : ℝ} {x : M} {d : TangentSpace I x}
    (hd : mvfderiv I f x d ≤ 0) : mfStrongCurvature I f T c₂ α x d ↔
      mfWeakCurvature I f T c₂ α x d ∧ mfPrintedStrongCurvature I f T c₂ α x d := by
  rw [mfStrongCurvature_iff, mfWeakCurvature_iff, mfPrintedStrongCurvature_iff, abs_le,
    abs_of_nonpos hd]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

section StrongLineSearch
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [∀ x : M, CompleteSpace (TangentSpace I x)]
/-- Strong-Hilbert Riemannian Armijo condition. -/
def strongRiemArmijo (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ) (x : M)
    (d : TangentSpace I x) : Prop :=
  f (R x (α • d)) ≤ f x + c₁ * α * inner ℝ (strongMgradient I f x) d
/-- Characterization of `strongRiemArmijo`. -/
@[simp, grind =] theorem strongRiemArmijo_iff (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ)
    (x : M) (d : TangentSpace I x) : strongRiemArmijo I f R c₁ α x d ↔
      f (R x (α • d)) ≤ f x + c₁ * α * inner ℝ (strongMgradient I f x) d := by rfl
/-- Equivalence of `strongRiemArmijo` and `mfArmijo`. -/
theorem strongRiemArmijo_iff_mfArmijo (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ) (x : M)
    (d : TangentSpace I x) : strongRiemArmijo I f R c₁ α x d ↔ mfArmijo I f R c₁ α x d := by
  rw [strongRiemArmijo_iff, mfArmijo_iff, inner_strongMgradient]
/-- Strong-Hilbert Riemannian Goldstein condition. -/
def strongRiemGoldstein (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ) (x : M)
    (d : TangentSpace I x) : Prop :=
  f x + (1 - c₁) * α * inner ℝ (strongMgradient I f x) d ≤ f (R x (α • d))
/-- Characterization of `strongRiemGoldstein`. -/
@[simp, grind =] theorem strongRiemGoldstein_iff (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ)
    (x : M) (d : TangentSpace I x) : strongRiemGoldstein I f R c₁ α x d ↔
      f x + (1 - c₁) * α * inner ℝ (strongMgradient I f x) d ≤ f (R x (α • d)) := by rfl
/-- Equivalence of `strongRiemGoldstein` and `mfGoldstein`. -/
theorem strongRiemGoldstein_iff_mfGoldstein (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ) (x : M)
    (d : TangentSpace I x) : strongRiemGoldstein I f R c₁ α x d ↔ mfGoldstein I f R c₁ α x d := by
  rw [strongRiemGoldstein_iff, mfGoldstein_iff, inner_strongMgradient]
/-- Strong-Hilbert Riemannian weak curvature condition. -/
def strongRiemWeakCurvature (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (c₂ α : ℝ)
    (x : M) (d : TangentSpace I x) : Prop :=
  c₂ * inner ℝ (strongMgradient I f x) d ≤
    inner ℝ (strongMgradient I f (R x (α • d))) (T x (α • d) d)
/-- Characterization of `strongRiemWeakCurvature`. -/
@[simp, grind =] theorem strongRiemWeakCurvature_iff (f : M → ℝ) {R : Retraction I M}
    (T : VectorTransport R) (c₂ α : ℝ) (x : M) (d : TangentSpace I x) :
    strongRiemWeakCurvature I f T c₂ α x d ↔ c₂ * inner ℝ (strongMgradient I f x) d ≤
      inner ℝ (strongMgradient I f (R x (α • d))) (T x (α • d) d) := by rfl
/-- Equivalence of `strongRiemWeakCurvature` and `mfWeakCurvature`. -/
theorem strongRiemWeakCurvature_iff_mfWeakCurvature (f : M → ℝ) {R : Retraction I M}
    (T : VectorTransport R) (c₂ α : ℝ) (x : M) (d : TangentSpace I x) :
    strongRiemWeakCurvature I f T c₂ α x d ↔ mfWeakCurvature I f T c₂ α x d := by
  simp only [strongRiemWeakCurvature_iff, mfWeakCurvature_iff, inner_strongMgradient]
/-- Strong-Hilbert Riemannian strong curvature condition. -/
def strongRiemStrongCurvature (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (c₂ α : ℝ)
    (x : M) (d : TangentSpace I x) : Prop :=
  |inner ℝ (strongMgradient I f (R x (α • d))) (T x (α • d) d)| ≤
    c₂ * |inner ℝ (strongMgradient I f x) d|
/-- Characterization of `strongRiemStrongCurvature`. -/
@[simp, grind =] theorem strongRiemStrongCurvature_iff (f : M → ℝ) {R : Retraction I M}
    (T : VectorTransport R) (c₂ α : ℝ) (x : M) (d : TangentSpace I x) :
    strongRiemStrongCurvature I f T c₂ α x d ↔
      |inner ℝ (strongMgradient I f (R x (α • d))) (T x (α • d) d)| ≤
        c₂ * |inner ℝ (strongMgradient I f x) d| := by rfl
/-- Equivalence of `strongRiemStrongCurvature` and `mfStrongCurvature`. -/
theorem strongRiemStrongCurvature_iff_mfStrongCurvature (f : M → ℝ) {R : Retraction I M}
    (T : VectorTransport R) (c₂ α : ℝ) (x : M) (d : TangentSpace I x) :
    strongRiemStrongCurvature I f T c₂ α x d ↔ mfStrongCurvature I f T c₂ α x d := by
  simp only [strongRiemStrongCurvature_iff, mfStrongCurvature_iff, inner_strongMgradient]
end StrongLineSearch

section FiniteDimLineSearch
variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
/-- Finite-dimensional Riemannian Armijo condition. -/
def riemArmijo (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ) (x : M) (d : TangentSpace I x) :
    Prop := f (R x (α • d)) ≤ f x + c₁ * α * inner ℝ (mgradient I f x) d
/-- Characterization of `riemArmijo`. -/
@[simp, grind =] theorem riemArmijo_iff (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ) (x : M)
    (d : TangentSpace I x) : riemArmijo I f R c₁ α x d ↔
      f (R x (α • d)) ≤ f x + c₁ * α * inner ℝ (mgradient I f x) d := by rfl
/-- Equivalence of `riemArmijo` and `mfArmijo`. -/
theorem riemArmijo_iff_mfArmijo (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ) (x : M)
    (d : TangentSpace I x) : riemArmijo I f R c₁ α x d ↔ mfArmijo I f R c₁ α x d := by
  rw [riemArmijo_iff, mfArmijo_iff, TauCeti.Manifold.inner_mgradient]
/-- Finite-dimensional Riemannian Goldstein condition. -/
def riemGoldstein (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ) (x : M) (d : TangentSpace I x) :
    Prop := f x + (1 - c₁) * α * inner ℝ (mgradient I f x) d ≤ f (R x (α • d))
/-- Characterization of `riemGoldstein`. -/
@[simp, grind =] theorem riemGoldstein_iff (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ) (x : M)
    (d : TangentSpace I x) : riemGoldstein I f R c₁ α x d ↔
      f x + (1 - c₁) * α * inner ℝ (mgradient I f x) d ≤ f (R x (α • d)) := by rfl
/-- Equivalence of `riemGoldstein` and `mfGoldstein`. -/
theorem riemGoldstein_iff_mfGoldstein (f : M → ℝ) (R : Retraction I M) (c₁ α : ℝ) (x : M)
    (d : TangentSpace I x) : riemGoldstein I f R c₁ α x d ↔ mfGoldstein I f R c₁ α x d := by
  rw [riemGoldstein_iff, mfGoldstein_iff, TauCeti.Manifold.inner_mgradient]
/-- Finite-dimensional Riemannian weak curvature condition. -/
def riemWeakCurvature (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (c₂ α : ℝ)
    (x : M) (d : TangentSpace I x) : Prop :=
  c₂ * inner ℝ (mgradient I f x) d ≤ inner ℝ (mgradient I f (R x (α • d))) (T x (α • d) d)
/-- Characterization of `riemWeakCurvature`. -/
@[simp, grind =] theorem riemWeakCurvature_iff (f : M → ℝ) {R : Retraction I M}
    (T : VectorTransport R) (c₂ α : ℝ) (x : M) (d : TangentSpace I x) :
    riemWeakCurvature I f T c₂ α x d ↔ c₂ * inner ℝ (mgradient I f x) d ≤
      inner ℝ (mgradient I f (R x (α • d))) (T x (α • d) d) := by rfl
/-- Equivalence of `riemWeakCurvature` and `mfWeakCurvature`. -/
theorem riemWeakCurvature_iff_mfWeakCurvature (f : M → ℝ) {R : Retraction I M}
    (T : VectorTransport R) (c₂ α : ℝ) (x : M) (d : TangentSpace I x) :
    riemWeakCurvature I f T c₂ α x d ↔ mfWeakCurvature I f T c₂ α x d := by
  simp only [riemWeakCurvature_iff, mfWeakCurvature_iff, TauCeti.Manifold.inner_mgradient]
/-- Standard finite-dimensional Riemannian strong curvature condition. -/
def riemStrongCurvature (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (c₂ α : ℝ)
    (x : M) (d : TangentSpace I x) : Prop :=
  |inner ℝ (mgradient I f (R x (α • d))) (T x (α • d) d)| ≤ c₂ * |inner ℝ (mgradient I f x) d|
/-- Characterization of `riemStrongCurvature`. -/
@[simp, grind =] theorem riemStrongCurvature_iff (f : M → ℝ) {R : Retraction I M}
    (T : VectorTransport R) (c₂ α : ℝ) (x : M) (d : TangentSpace I x) :
    riemStrongCurvature I f T c₂ α x d ↔
      |inner ℝ (mgradient I f (R x (α • d))) (T x (α • d) d)| ≤
        c₂ * |inner ℝ (mgradient I f x) d| := by rfl
/-- Equivalence of `riemStrongCurvature` and `mfStrongCurvature`. -/
theorem riemStrongCurvature_iff_mfStrongCurvature (f : M → ℝ) {R : Retraction I M}
    (T : VectorTransport R) (c₂ α : ℝ) (x : M) (d : TangentSpace I x) :
    riemStrongCurvature I f T c₂ α x d ↔ mfStrongCurvature I f T c₂ α x d := by
  simp only [riemStrongCurvature_iff, mfStrongCurvature_iff, TauCeti.Manifold.inner_mgradient]
/-- One-sided Riemannian strong curvature inequality omitting the left-hand absolute value. -/
def riemPrintedStrongCurvature (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R)
    (c₂ α : ℝ) (x : M) (d : TangentSpace I x) : Prop :=
  inner ℝ (mgradient I f (R x (α • d))) (T x (α • d) d) ≤ c₂ * |inner ℝ (mgradient I f x) d|
/-- Characterization of `riemPrintedStrongCurvature`. -/
@[simp, grind =] theorem riemPrintedStrongCurvature_iff (f : M → ℝ) {R : Retraction I M}
    (T : VectorTransport R) (c₂ α : ℝ) (x : M) (d : TangentSpace I x) :
    riemPrintedStrongCurvature I f T c₂ α x d ↔
      inner ℝ (mgradient I f (R x (α • d))) (T x (α • d) d) ≤
        c₂ * |inner ℝ (mgradient I f x) d| := by rfl
/-- Equivalence of `riemPrintedStrongCurvature` and `mfPrintedStrongCurvature`. -/
theorem riemPrintedStrongCurvature_iff_mfPrintedStrongCurvature (f : M → ℝ) {R : Retraction I M}
    (T : VectorTransport R) (c₂ α : ℝ) (x : M) (d : TangentSpace I x) :
    riemPrintedStrongCurvature I f T c₂ α x d ↔ mfPrintedStrongCurvature I f T c₂ α x d := by
  simp only [riemPrintedStrongCurvature_iff, mfPrintedStrongCurvature_iff,
    TauCeti.Manifold.inner_mgradient]
end FiniteDimLineSearch

section WolfeBridges
/-- Bridge between scalar `SatisfiesArmijo` along a retraction curve and `mfArmijo`. -/
theorem satisfiesArmijo_retraction_iff (R : Retraction I M) {f : M → ℝ} {c₁ α : ℝ} {x : M}
    {d : TangentSpace I x} (hα : 0 < α) (hf0 : MDifferentiableAt I 𝓘(ℝ) f x) :
    SatisfiesArmijo (fun t : ℝ ↦ f (R x (t • d))) c₁ α ↔ mfArmijo I f R c₁ α x d := by
  rw [satisfiesArmijo_iff_of_hasDerivAt (hasDerivAt_comp_retraction_line_zero R hf0),
    zero_smul, R.apply_zero_eq, mfArmijo_iff]; exact and_iff_right hα
/-- Bridge between scalar `SatisfiesWeakWolfe` along a retraction curve and `mfArmijo` with
`mfWeakCurvature` under `R.diffTransport`. -/
theorem satisfiesWeakWolfe_retraction_iff (R : Retraction I M) {f : M → ℝ} {c₁ c₂ α : ℝ} {x : M}
    {d : TangentSpace I x} (hα : 0 < α) (hf0 : MDifferentiableAt I 𝓘(ℝ) f x)
    (hfα : MDifferentiableAt I 𝓘(ℝ) f (R x (α • d))) :
    SatisfiesWeakWolfe (fun t : ℝ ↦ f (R x (t • d))) c₁ c₂ α ↔
      mfArmijo I f R c₁ α x d ∧ mfWeakCurvature I f R.diffTransport c₂ α x d := by
  rw [satisfiesWeakWolfe_iff_of_hasDerivAt (hasDerivAt_comp_retraction_line_zero R hf0)
      (hasDerivAt_comp_retraction_line R hfα), zero_smul, R.apply_zero_eq, mfArmijo_iff,
    mfWeakCurvature_iff]; exact ⟨fun ⟨_, ha, hc⟩ ↦ ⟨ha, hc⟩, fun ⟨ha, hc⟩ ↦ ⟨hα, ha, hc⟩⟩
/-- Bridge between scalar `SatisfiesStrongWolfe` along a retraction curve and `mfArmijo` with
`mfStrongCurvature` under `R.diffTransport`. -/
theorem satisfiesStrongWolfe_retraction_iff (R : Retraction I M) {f : M → ℝ} {c₁ c₂ α : ℝ} {x : M}
    {d : TangentSpace I x} (hα : 0 < α) (hf0 : MDifferentiableAt I 𝓘(ℝ) f x)
    (hfα : MDifferentiableAt I 𝓘(ℝ) f (R x (α • d))) :
    SatisfiesStrongWolfe (fun t : ℝ ↦ f (R x (t • d))) c₁ c₂ α ↔
      mfArmijo I f R c₁ α x d ∧ mfStrongCurvature I f R.diffTransport c₂ α x d := by
  rw [satisfiesStrongWolfe_iff_of_hasDerivAt (hasDerivAt_comp_retraction_line_zero R hf0)
      (hasDerivAt_comp_retraction_line R hfα), zero_smul, R.apply_zero_eq, mfArmijo_iff,
    mfStrongCurvature_iff]; exact ⟨fun ⟨_, ha, hc⟩ ↦ ⟨ha, hc⟩, fun ⟨ha, hc⟩ ↦ ⟨hα, ha, hc⟩⟩
variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
/-- Bridge between scalar `SatisfiesArmijo` along a retraction curve and `riemArmijo`. -/
theorem satisfiesArmijo_retraction_iff_riem (R : Retraction I M) {f : M → ℝ} {c₁ α : ℝ} {x : M}
    {d : TangentSpace I x} (hα : 0 < α) (hf0 : MDifferentiableAt I 𝓘(ℝ) f x) :
    SatisfiesArmijo (fun t : ℝ ↦ f (R x (t • d))) c₁ α ↔ riemArmijo I f R c₁ α x d := by
  rw [satisfiesArmijo_retraction_iff I R hα hf0, riemArmijo_iff_mfArmijo]
/-- Bridge between scalar `SatisfiesWeakWolfe` and finite-dimensional Riemannian weak Wolfe. -/
theorem satisfiesWeakWolfe_retraction_iff_riem (R : Retraction I M) {f : M → ℝ} {c₁ c₂ α : ℝ}
    {x : M} {d : TangentSpace I x} (hα : 0 < α) (hf0 : MDifferentiableAt I 𝓘(ℝ) f x)
    (hfα : MDifferentiableAt I 𝓘(ℝ) f (R x (α • d))) :
    SatisfiesWeakWolfe (fun t : ℝ ↦ f (R x (t • d))) c₁ c₂ α ↔
      riemArmijo I f R c₁ α x d ∧ riemWeakCurvature I f R.diffTransport c₂ α x d := by
  rw [satisfiesWeakWolfe_retraction_iff I R hα hf0 hfα, riemArmijo_iff_mfArmijo,
    riemWeakCurvature_iff_mfWeakCurvature]
/-- Bridge between scalar `SatisfiesStrongWolfe` and finite-dimensional Riemannian strong Wolfe. -/
theorem satisfiesStrongWolfe_retraction_iff_riem (R : Retraction I M) {f : M → ℝ} {c₁ c₂ α : ℝ}
    {x : M} {d : TangentSpace I x} (hα : 0 < α) (hf0 : MDifferentiableAt I 𝓘(ℝ) f x)
    (hfα : MDifferentiableAt I 𝓘(ℝ) f (R x (α • d))) :
    SatisfiesStrongWolfe (fun t : ℝ ↦ f (R x (t • d))) c₁ c₂ α ↔
      riemArmijo I f R c₁ α x d ∧ riemStrongCurvature I f R.diffTransport c₂ α x d := by
  rw [satisfiesStrongWolfe_retraction_iff I R hα hf0 hfα, riemArmijo_iff_mfArmijo,
    riemStrongCurvature_iff_mfStrongCurvature]
end WolfeBridges
end ManifoldLineSearch

section EuclideanLineSearchBridges
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Equivalence of `eucArmijo` and `strongRiemArmijo` on any real Hilbert space. -/
theorem eucArmijo_iff_strongRiemArmijo (f : E → ℝ) (c₁ α : ℝ) (x d : E) :
    eucArmijo f c₁ α x d ↔ strongRiemArmijo 𝓘(ℝ, E) f (Retraction.euclidean E) c₁ α x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) := by
  rw [eucArmijo_iff, strongRiemArmijo_iff, inner_strongMgrad_euc,
    ContinuousLinearEquiv.apply_symm_apply, euc_step_eq]
/-- Equivalence of `eucGoldstein` and `strongRiemGoldstein` on any real Hilbert space. -/
theorem eucGoldstein_iff_strongRiemGoldstein (f : E → ℝ) (c₁ α : ℝ) (x d : E) :
    eucGoldstein f c₁ α x d ↔ strongRiemGoldstein 𝓘(ℝ, E) f (Retraction.euclidean E) c₁ α x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) := by
  rw [eucGoldstein_iff, strongRiemGoldstein_iff, inner_strongMgrad_euc,
    ContinuousLinearEquiv.apply_symm_apply, euc_step_eq]
/-- Equivalence of `eucWeakCurvature` and `strongRiemWeakCurvature` on any real Hilbert space. -/
theorem eucWeakCurvature_iff_strongRiemWeakCurvature (f : E → ℝ) (c₂ α : ℝ) (x d : E) :
    eucWeakCurvature f c₂ α x d ↔ strongRiemWeakCurvature 𝓘(ℝ, E) f (VectorTransport.euclidean E)
      c₂ α x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) := by
  rw [eucWeakCurvature_iff, strongRiemWeakCurvature_iff, inner_strongMgrad_euc,
    inner_strongMgrad_euc, VectorTransport.euclidean_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, euc_step_eq]
/-- Equivalence of `eucStrongCurvature` and `strongRiemStrongCurvature` on a real Hilbert space. -/
theorem eucStrongCurvature_iff_strongRiemStrongCurvature (f : E → ℝ) (c₂ α : ℝ) (x d : E) :
    eucStrongCurvature f c₂ α x d ↔
      strongRiemStrongCurvature 𝓘(ℝ, E) f (VectorTransport.euclidean E) c₂ α x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) := by
  rw [eucStrongCurvature_iff, strongRiemStrongCurvature_iff, inner_strongMgrad_euc,
    inner_strongMgrad_euc, VectorTransport.euclidean_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, euc_step_eq]
variable [FiniteDimensional ℝ E]
/-- Equivalence of `eucArmijo` and `riemArmijo` in finite dimensions. -/
theorem eucArmijo_iff_riemArmijo (f : E → ℝ) (c₁ α : ℝ) (x d : E) :
    eucArmijo f c₁ α x d ↔ riemArmijo 𝓘(ℝ, E) f (Retraction.euclidean E) c₁ α x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) := by
  rw [eucArmijo_iff_strongRiemArmijo, strongRiemArmijo_iff, riemArmijo_iff,
    strongMgradient_eq_mgradient]
/-- Equivalence of `eucGoldstein` and `riemGoldstein` in finite dimensions. -/
theorem eucGoldstein_iff_riemGoldstein (f : E → ℝ) (c₁ α : ℝ) (x d : E) :
    eucGoldstein f c₁ α x d ↔ riemGoldstein 𝓘(ℝ, E) f (Retraction.euclidean E) c₁ α x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) := by
  rw [eucGoldstein_iff_strongRiemGoldstein, strongRiemGoldstein_iff, riemGoldstein_iff,
    strongMgradient_eq_mgradient]
/-- Equivalence of `eucWeakCurvature` and `riemWeakCurvature` in finite dimensions. -/
theorem eucWeakCurvature_iff_riemWeakCurvature (f : E → ℝ) (c₂ α : ℝ) (x d : E) :
    eucWeakCurvature f c₂ α x d ↔ riemWeakCurvature 𝓘(ℝ, E) f (VectorTransport.euclidean E) c₂ α x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) := by
  rw [eucWeakCurvature_iff_strongRiemWeakCurvature]
  simp only [strongRiemWeakCurvature_iff, riemWeakCurvature_iff, strongMgradient_eq_mgradient]
/-- Equivalence of `eucStrongCurvature` and `riemStrongCurvature` in finite dimensions. -/
theorem eucStrongCurvature_iff_riemStrongCurvature (f : E → ℝ) (c₂ α : ℝ) (x d : E) :
    eucStrongCurvature f c₂ α x d ↔ riemStrongCurvature 𝓘(ℝ, E) f (VectorTransport.euclidean E)
      c₂ α x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) := by
  rw [eucStrongCurvature_iff_strongRiemStrongCurvature]
  simp only [strongRiemStrongCurvature_iff, riemStrongCurvature_iff, strongMgradient_eq_mgradient]
/-- Equivalence of `eucPrintedStrongCurvature` and `riemPrintedStrongCurvature` in finite
dimensions. -/
theorem eucPrintedStrongCurvature_iff_riemPrintedStrongCurvature (f : E → ℝ) (c₂ α : ℝ)
    (x d : E) : eucPrintedStrongCurvature f c₂ α x d ↔
      riemPrintedStrongCurvature 𝓘(ℝ, E) f (VectorTransport.euclidean E) c₂ α x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) := by
  rw [eucPrintedStrongCurvature_iff, riemPrintedStrongCurvature_iff, inner_mgrad_euc,
    inner_mgrad_euc, VectorTransport.euclidean_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, euc_step_eq]
end EuclideanLineSearchBridges

/-- On `f x = (x - 1)^2` at `x = 0, d = 1, c₂ = 1 / 2, α = 1 / 100`, Armijo (`c₁ = 1 / 4`) and all
three one-sided strong curvature inequalities hold, whereas weak curvature, standard strong
curvature, and `SatisfiesStrongWolfe` fail. -/
theorem printedStrongCurvature_erratum :
    let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
    let d₀ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1
    eucArmijo f (1 / 4) (1 / 100) 0 1 ∧ eucPrintedStrongCurvature f (1 / 2) (1 / 100) 0 1 ∧
      riemPrintedStrongCurvature 𝓘(ℝ, ℝ) f (VectorTransport.euclidean ℝ) (1 / 2) (1 / 100) 0 d₀ ∧
      mfPrintedStrongCurvature 𝓘(ℝ, ℝ) f (VectorTransport.euclidean ℝ) (1 / 2) (1 / 100) 0 d₀ ∧
      ¬ eucWeakCurvature f (1 / 2) (1 / 100) 0 1 ∧ ¬ eucStrongCurvature f (1 / 2) (1 / 100) 0 1 ∧
      ¬ riemStrongCurvature 𝓘(ℝ, ℝ) f (VectorTransport.euclidean ℝ) (1 / 2) (1 / 100) 0 d₀ ∧
      ¬ mfStrongCurvature 𝓘(ℝ, ℝ) f (VectorTransport.euclidean ℝ) (1 / 2) (1 / 100) 0 d₀ ∧
      ∀ c₁ : ℝ, ¬ SatisfiesStrongWolfe
        (fun t : ℝ ↦ f (Retraction.euclidean ℝ (0 : ℝ) (t • d₀))) c₁ (1 / 2) (1 / 100) := by
  intro f d₀
  have hd : ∀ t : ℝ, HasDerivAt f (2 * (t - 1)) t := fun t ↦ by
    simpa [f] using ((hasDerivAt_id' t).sub_const 1).fun_pow 2
  have hg0 : gradient f 0 = -2 := by simpa using gradient_real_eq (hd 0)
  have hgα : gradient f (0 + (1 / 100 : ℝ) • (1 : ℝ)) = -99 / 50 := by
    have h := gradient_real_eq (hd (0 + (1 / 100 : ℝ) • (1 : ℝ))); norm_num at h ⊢; exact h
  have harm : eucArmijo f (1 / 4) (1 / 100) 0 1 := by
    rw [eucArmijo_iff, hg0]; dsimp [f]; norm_num
  have hpr : eucPrintedStrongCurvature f (1 / 2) (1 / 100) 0 1 := by
    rw [eucPrintedStrongCurvature_iff, hg0, hgα]; norm_num
  have hnw : ¬ eucWeakCurvature f (1 / 2) (1 / 100) 0 1 := by
    rw [eucWeakCurvature_iff, hg0, hgα]; norm_num
  have hns : ¬ eucStrongCurvature f (1 / 2) (1 / 100) 0 1 := by
    rw [eucStrongCurvature_iff, hg0, hgα]; norm_num
  have hpr_r :=
    (eucPrintedStrongCurvature_iff_riemPrintedStrongCurvature f (1 / 2) (1 / 100) 0 1).mp hpr
  have hns_r : ¬ riemStrongCurvature 𝓘(ℝ, ℝ) f (VectorTransport.euclidean ℝ)
      (1 / 2) (1 / 100) 0 d₀ :=
    fun h ↦ hns ((eucStrongCurvature_iff_riemStrongCurvature f (1 / 2) (1 / 100) 0 1).mpr h)
  have hns_m : ¬ mfStrongCurvature 𝓘(ℝ, ℝ) f (VectorTransport.euclidean ℝ)
      (1 / 2) (1 / 100) 0 d₀ :=
    fun h ↦ hns_r ((riemStrongCurvature_iff_mfStrongCurvature 𝓘(ℝ, ℝ) f
      (VectorTransport.euclidean ℝ) (1 / 2) (1 / 100) 0 d₀).mpr h)
  refine ⟨harm, hpr, hpr_r, (riemPrintedStrongCurvature_iff_mfPrintedStrongCurvature 𝓘(ℝ, ℝ) f
    (VectorTransport.euclidean ℝ) (1 / 2) (1 / 100) 0 d₀).mp hpr_r, hnw, hns, hns_r, hns_m,
    fun c₁ hsw ↦ ?_⟩
  have hm := ((satisfiesStrongWolfe_retraction_iff 𝓘(ℝ, ℝ) (Retraction.euclidean ℝ)
    (by norm_num : (0 : ℝ) < 1 / 100) (hd 0).differentiableAt.mdifferentiableAt
    (hd _).differentiableAt.mdifferentiableAt).mp hsw).2
  rw [mfStrongCurvature_iff, diffTransport_euclidean_apply] at hm; exact hns_m hm
end LineSearchConditions

/-! ### 2. Step Size Strategies -/

section StepSizeStrategies
section Polyak
section EuclideanPolyak
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Euclidean Polyak step size `(f x - fStar) / ‖∇f(x)‖ ^ 2`. -/
def eucPolyakStepSize (f : E → ℝ) (fStar : ℝ) (x : E) : ℝ := (f x - fStar) / ‖gradient f x‖ ^ 2
/-- Fréchet-derivative formula for `eucPolyakStepSize`. -/
theorem eucPolyakStepSize_eq_fderiv (f : E → ℝ) (fStar : ℝ) (x : E) :
    eucPolyakStepSize f fStar x = (f x - fStar) / fderiv ℝ f x (gradient f x) := by
  rw [eucPolyakStepSize, fderiv_gradient_eq_norm_sq]
end EuclideanPolyak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
section StrongPolyak
variable [∀ x : M, CompleteSpace (TangentSpace I x)]
/-- Strong-Hilbert Riemannian Polyak step size. -/
def strongRiemPolyakStepSize (f : M → ℝ) (fStar : ℝ) (x : M) : ℝ :=
  (f x - fStar) / ‖strongMgradient I f x‖ ^ 2
/-- Strong-Hilbert metric-free Polyak step size. -/
def strongMfPolyakStepSize (f : M → ℝ) (fStar : ℝ) (x : M) : ℝ :=
  (f x - fStar) / mvfderiv I f x (strongMgradient I f x)
/-- Equality of `strongRiemPolyakStepSize` and `strongMfPolyakStepSize`. -/
theorem strongRiemPolyakStepSize_eq_strongMfPolyakStepSize (f : M → ℝ) (fStar : ℝ) (x : M) :
    strongRiemPolyakStepSize I f fStar x = strongMfPolyakStepSize I f fStar x := by
  rw [strongRiemPolyakStepSize, strongMfPolyakStepSize, mvfderiv_apply_strongMgradient]
end StrongPolyak

section FiniteDimPolyak
variable [IsManifold I 1 M] [FiniteDimensional ℝ E]
/-- Finite-dimensional Riemannian Polyak step size. -/
def riemPolyakStepSize (f : M → ℝ) (fStar : ℝ) (x : M) : ℝ := (f x - fStar) / ‖mgradient I f x‖ ^ 2
/-- Finite-dimensional metric-free Polyak step size. -/
def mfPolyakStepSize (f : M → ℝ) (fStar : ℝ) (x : M) : ℝ :=
  (f x - fStar) / mvfderiv I f x (mgradient I f x)
/-- Equality of `riemPolyakStepSize` and `mfPolyakStepSize`. -/
theorem riemPolyakStepSize_eq_mfPolyakStepSize (f : M → ℝ) (fStar : ℝ) (x : M) :
    riemPolyakStepSize I f fStar x = mfPolyakStepSize I f fStar x := by
  rw [riemPolyakStepSize, mfPolyakStepSize, mvfderiv_mgradient_eq_norm_sq]
end FiniteDimPolyak
end Polyak

/-- Equality of `eucPolyakStepSize` and `strongRiemPolyakStepSize` on any real Hilbert space. -/
theorem eucPolyakStepSize_eq_strongRiemPolyakStepSize {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (fStar : ℝ) (x : E) :
    eucPolyakStepSize f fStar x = strongRiemPolyakStepSize 𝓘(ℝ, E) f fStar x := by
  rw [eucPolyakStepSize, strongRiemPolyakStepSize, norm_strongMgrad_euc]
/-- Equality of `eucPolyakStepSize` and `riemPolyakStepSize` in finite dimensions. -/
theorem eucPolyakStepSize_eq_riemPolyakStepSize {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (fStar : ℝ) (x : E) :
    eucPolyakStepSize f fStar x = riemPolyakStepSize 𝓘(ℝ, E) f fStar x := by
  rw [eucPolyakStepSize, riemPolyakStepSize, norm_mgrad_euc]

section BarzilaiBorwein
section EuclideanBB
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Euclidean long Barzilai–Borwein step size. -/
def eucBBLong (f : E → ℝ) (xPrev xCurr : E) : ℝ :=
  inner ℝ (xCurr - xPrev) (xCurr - xPrev) /
    inner ℝ (xCurr - xPrev) (gradient f xCurr - gradient f xPrev)
/-- Euclidean short Barzilai–Borwein step size. -/
def eucBBShort (f : E → ℝ) (xPrev xCurr : E) : ℝ :=
  inner ℝ (xCurr - xPrev) (gradient f xCurr - gradient f xPrev) /
    inner ℝ (gradient f xCurr - gradient f xPrev) (gradient f xCurr - gradient f xPrev)
end EuclideanBB

section ManifoldBB
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
section StrongBB
variable [∀ x : M, CompleteSpace (TangentSpace I x)]
/-- Strong-Hilbert Riemannian long Barzilai–Borwein step size. -/
def strongRiemBBLong (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (αPrev : ℝ)
    (xPrev : M) : ℝ :=
  let gPrev := strongMgradient I f xPrev; let tg := T xPrev ((-αPrev) • gPrev) gPrev
  αPrev * ‖gPrev‖ ^ 2 / inner ℝ tg (tg - strongMgradient I f (R xPrev ((-αPrev) • gPrev)))
/-- Strong-Hilbert metric-free long Barzilai–Borwein step size. -/
def strongMfBBLong (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (αPrev : ℝ)
    (xPrev : M) : ℝ :=
  let gPrev := strongMgradient I f xPrev; let xCurr := R xPrev ((-αPrev) • gPrev)
  αPrev * mvfderiv I f xPrev gPrev /
    (mvfderiv I f xPrev gPrev - mvfderiv I f xCurr (T xPrev ((-αPrev) • gPrev) gPrev))
/-- Strong-Hilbert Riemannian short Barzilai–Borwein step size. -/
def strongRiemBBShort (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (αPrev : ℝ)
    (xPrev : M) : ℝ :=
  let gPrev := strongMgradient I f xPrev
  let gCurr := strongMgradient I f (R xPrev ((-αPrev) • gPrev))
  let tg := T xPrev ((-αPrev) • gPrev) gPrev
  αPrev * inner ℝ tg (tg - gCurr) / inner ℝ (gCurr - tg) (gCurr - tg)
/-- Strong-Hilbert metric-free short Barzilai–Borwein step size. -/
def strongMfBBShort (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (αPrev : ℝ)
    (xPrev : M) : ℝ :=
  let gPrev := strongMgradient I f xPrev; let xCurr := R xPrev ((-αPrev) • gPrev)
  let gCurr := strongMgradient I f xCurr; let tg := T xPrev ((-αPrev) • gPrev) gPrev
  αPrev * (mvfderiv I f xPrev gPrev - mvfderiv I f xCurr tg) /
    (mvfderiv I f xPrev gPrev + mvfderiv I f xCurr (gCurr - (2 : ℝ) • tg))
/-- Isometric vector transports equate `strongRiemBBLong` and `strongMfBBLong`. -/
theorem strongRiemBBLong_eq_strongMfBBLong {f : M → ℝ} {R : Retraction I M} {T : VectorTransport R}
    (hT : IsIsometricVectorTransport T) (αPrev : ℝ) (xPrev : M) :
    strongRiemBBLong I f T αPrev xPrev = strongMfBBLong I f T αPrev xPrev := by
  dsimp only [strongRiemBBLong, strongMfBBLong]
  rw [mvfderiv_apply_strongMgradient, inner_sub_right, hT.inner_eq, real_inner_self_eq_norm_sq,
    real_inner_comm, inner_strongMgradient]
/-- Isometric vector transports equate `strongRiemBBShort` and `strongMfBBShort`. -/
theorem strongRiemBBShort_eq_strongMfBBShort {f : M → ℝ} {R : Retraction I M}
    {T : VectorTransport R} (hT : IsIsometricVectorTransport T) (αPrev : ℝ) (xPrev : M) :
    strongRiemBBShort I f T αPrev xPrev = strongMfBBShort I f T αPrev xPrev := by
  dsimp only [strongRiemBBShort, strongMfBBShort]
  rw [inner_sub_right, inner_sub_left, inner_sub_right, inner_sub_right, hT.inner_eq,
    real_inner_self_eq_norm_sq, mvfderiv_apply_strongMgradient, inner_strongMgradient,
    real_inner_comm, inner_strongMgradient, map_sub, map_smul, smul_eq_mul]
  ring_nf
end StrongBB

section FiniteDimBB
variable [FiniteDimensional ℝ E]
/-- Finite-dimensional Riemannian long Barzilai–Borwein step size using `‖g_{k-1}‖ ^ 2`. -/
def riemBBLong (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (αPrev : ℝ) (xPrev : M) :
    ℝ :=
  let gPrev := mgradient I f xPrev; let tg := T xPrev ((-αPrev) • gPrev) gPrev
  αPrev * ‖gPrev‖ ^ 2 / inner ℝ tg (tg - mgradient I f (R xPrev ((-αPrev) • gPrev)))
/-- Riemannian long Barzilai–Borwein variant with current-iterate gradient norm in the numerator. -/
def riemPrintedBBLong (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (αPrev : ℝ)
    (xPrev : M) : ℝ :=
  let gPrev := mgradient I f xPrev; let gCurr := mgradient I f (R xPrev ((-αPrev) • gPrev))
  αPrev * ‖gCurr‖ ^ 2 / inner ℝ (T xPrev ((-αPrev) • gPrev) gPrev)
    (T xPrev ((-αPrev) • gPrev) gPrev - gCurr)
/-- Finite-dimensional metric-free long Barzilai–Borwein step size. -/
def mfBBLong (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (αPrev : ℝ) (xPrev : M) :
    ℝ :=
  let gPrev := mgradient I f xPrev; let xCurr := R xPrev ((-αPrev) • gPrev)
  αPrev * mvfderiv I f xPrev gPrev /
    (mvfderiv I f xPrev gPrev - mvfderiv I f xCurr (T xPrev ((-αPrev) • gPrev) gPrev))
/-- Finite-dimensional Riemannian short Barzilai–Borwein step size. -/
def riemBBShort (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (αPrev : ℝ) (xPrev : M) :
    ℝ :=
  let gPrev := mgradient I f xPrev; let gCurr := mgradient I f (R xPrev ((-αPrev) • gPrev))
  let tg := T xPrev ((-αPrev) • gPrev) gPrev
  αPrev * inner ℝ tg (tg - gCurr) / inner ℝ (gCurr - tg) (gCurr - tg)
/-- Finite-dimensional metric-free short Barzilai–Borwein step size. -/
def mfBBShort (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (αPrev : ℝ) (xPrev : M) :
    ℝ :=
  let gPrev := mgradient I f xPrev; let xCurr := R xPrev ((-αPrev) • gPrev)
  let gCurr := mgradient I f xCurr; let tg := T xPrev ((-αPrev) • gPrev) gPrev
  αPrev * (mvfderiv I f xPrev gPrev - mvfderiv I f xCurr tg) /
    (mvfderiv I f xPrev gPrev + mvfderiv I f xCurr (gCurr - (2 : ℝ) • tg))
/-- Unparenthesized metric-free short Barzilai–Borwein numerator variant. -/
def mfPrintedBBShort (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (αPrev : ℝ)
    (xPrev : M) : ℝ :=
  let gPrev := mgradient I f xPrev; let xCurr := R xPrev ((-αPrev) • gPrev)
  let gCurr := mgradient I f xCurr; let tg := T xPrev ((-αPrev) • gPrev) gPrev
  (αPrev * mvfderiv I f xPrev gPrev - mvfderiv I f xCurr tg) /
    (mvfderiv I f xPrev gPrev + mvfderiv I f xCurr (gCurr - (2 : ℝ) • tg))
/-- Isometric vector transports equate `riemBBLong` and `mfBBLong`. -/
theorem riemBBLong_eq_mfBBLong {f : M → ℝ} {R : Retraction I M} {T : VectorTransport R}
    (hT : IsIsometricVectorTransport T) (αPrev : ℝ) (xPrev : M) :
    riemBBLong I f T αPrev xPrev = mfBBLong I f T αPrev xPrev := by
  dsimp only [riemBBLong, mfBBLong]
  rw [mvfderiv_mgradient_eq_norm_sq, inner_sub_right, hT.inner_eq, real_inner_self_eq_norm_sq,
    real_inner_comm, TauCeti.Manifold.inner_mgradient]
/-- Isometric vector transports equate `riemBBShort` and `mfBBShort`. -/
theorem riemBBShort_eq_mfBBShort {f : M → ℝ} {R : Retraction I M} {T : VectorTransport R}
    (hT : IsIsometricVectorTransport T) (αPrev : ℝ) (xPrev : M) :
    riemBBShort I f T αPrev xPrev = mfBBShort I f T αPrev xPrev := by
  dsimp only [riemBBShort, mfBBShort]
  rw [inner_sub_right, inner_sub_left, inner_sub_right, inner_sub_right, hT.inner_eq,
    real_inner_self_eq_norm_sq, mvfderiv_mgradient_eq_norm_sq, TauCeti.Manifold.inner_mgradient,
    real_inner_comm, TauCeti.Manifold.inner_mgradient, map_sub, map_smul, smul_eq_mul]
  ring_nf
end FiniteDimBB
end ManifoldBB

/-- Parallel-transport corollary for Barzilai–Borwein long and short step sizes. -/
theorem riemBB_parallelTransport_eq_mfBB
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) (f : M → ℝ) (αPrev : ℝ) (xPrev : M) :
    riemBBLong I f (VectorTransport.parallelTransport I M hcomp) αPrev xPrev =
        mfBBLong I f (VectorTransport.parallelTransport I M hcomp) αPrev xPrev ∧
      riemBBShort I f (VectorTransport.parallelTransport I M hcomp) αPrev xPrev =
        mfBBShort I f (VectorTransport.parallelTransport I M hcomp) αPrev xPrev :=
  ⟨riemBBLong_eq_mfBBLong I (isIsometricVectorTransport_parallelTransport hcomp) αPrev xPrev,
    riemBBShort_eq_mfBBShort I (isIsometricVectorTransport_parallelTransport hcomp) αPrev xPrev⟩

section EuclideanBBBridge
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
private lemma euc_neg_strong_step_eq (f : E → ℝ) (αPrev : ℝ) (xPrev : E) :
    Retraction.euclidean E xPrev ((-αPrev) • strongMgradient 𝓘(ℝ, E) f xPrev) =
      xPrev - αPrev • gradient f xPrev := by
  rw [Retraction.euclidean_apply, map_smul, fromTangentSpace_strongMgradient_eq_gradient,
    neg_smul, ← sub_eq_add_neg]
/-- Equality of `eucBBLong` and `strongRiemBBLong` on any real Hilbert space. -/
theorem eucBBLong_eq_strongRiemBBLong (f : E → ℝ) (αPrev : ℝ) (xPrev : E) :
    eucBBLong f xPrev (xPrev - αPrev • gradient f xPrev) =
      strongRiemBBLong 𝓘(ℝ, E) f (VectorTransport.euclidean E) αPrev xPrev := by
  rcases eq_or_ne αPrev 0 with rfl | hα
  · simp [eucBBLong, strongRiemBBLong]
  · dsimp only [eucBBLong, strongRiemBBLong]
    rw [sub_sub_cancel_left, norm_strongMgrad_euc, inner_ts_eq, map_sub,
      VectorTransport.euclidean_apply, ContinuousLinearEquiv.apply_symm_apply,
      fromTangentSpace_strongMgradient_eq_gradient, fromTangentSpace_strongMgradient_eq_gradient,
      euc_neg_strong_step_eq, inner_neg_left, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, neg_neg, inner_neg_left,
      real_inner_smul_left, ← mul_neg, ← inner_neg_right, neg_sub]
    exact mul_div_mul_left _ _ hα
/-- Equality of `eucBBShort` and `strongRiemBBShort` on any real Hilbert space. -/
theorem eucBBShort_eq_strongRiemBBShort (f : E → ℝ) (αPrev : ℝ) (xPrev : E) :
    eucBBShort f xPrev (xPrev - αPrev • gradient f xPrev) =
      strongRiemBBShort 𝓘(ℝ, E) f (VectorTransport.euclidean E) αPrev xPrev := by
  dsimp only [eucBBShort, strongRiemBBShort]
  rw [sub_sub_cancel_left, inner_ts_eq, inner_ts_eq, map_sub, map_sub,
    VectorTransport.euclidean_apply, ContinuousLinearEquiv.apply_symm_apply,
    fromTangentSpace_strongMgradient_eq_gradient, fromTangentSpace_strongMgradient_eq_gradient,
    euc_neg_strong_step_eq, inner_neg_left, real_inner_smul_left, ← mul_neg, ← inner_neg_right,
    neg_sub]
variable [FiniteDimensional ℝ E]
/-- Equality of `eucBBLong` and `riemBBLong` in finite dimensions. -/
theorem eucBBLong_eq_riemBBLong (f : E → ℝ) (αPrev : ℝ) (xPrev : E) :
    eucBBLong f xPrev (xPrev - αPrev • gradient f xPrev) =
      riemBBLong 𝓘(ℝ, E) f (VectorTransport.euclidean E) αPrev xPrev := by
  rw [eucBBLong_eq_strongRiemBBLong]
  dsimp only [strongRiemBBLong, riemBBLong]
  have hg := strongMgradient_eq_mgradient 𝓘(ℝ, E) f xPrev
  rw [hg, strongMgradient_eq_mgradient]
/-- Equality of `eucBBShort` and `riemBBShort` in finite dimensions. -/
theorem eucBBShort_eq_riemBBShort (f : E → ℝ) (αPrev : ℝ) (xPrev : E) :
    eucBBShort f xPrev (xPrev - αPrev • gradient f xPrev) =
      riemBBShort 𝓘(ℝ, E) f (VectorTransport.euclidean E) αPrev xPrev := by
  rw [eucBBShort_eq_strongRiemBBShort]
  dsimp only [strongRiemBBShort, riemBBShort]
  have hg := strongMgradient_eq_mgradient 𝓘(ℝ, E) f xPrev
  rw [hg, strongMgradient_eq_mgradient]
end EuclideanBBBridge

/-- Scalar quadratic counterexamples on `f x = (1 / 2) * x ^ 2` showing that `riemPrintedBBLong`
(`1 / 4 ≠ 1` at `xPrev = 2, αPrev = 1 / 2`) and `mfPrintedBBShort` (`3 / 4 ≠ 1` at
`xPrev = 1, αPrev = 2`) differ from the Barzilai–Borwein step sizes. -/
theorem bb_errata_counterexamples :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let T := VectorTransport.euclidean ℝ
    (riemBBLong 𝓘(ℝ, ℝ) f T (1 / 2) 2 = 1 ∧ mfBBLong 𝓘(ℝ, ℝ) f T (1 / 2) 2 = 1 ∧
      eucBBLong f 2 (2 - (1 / 2 : ℝ) • gradient f 2) = 1 ∧
      riemPrintedBBLong 𝓘(ℝ, ℝ) f T (1 / 2) 2 = 1 / 4 ∧
      riemPrintedBBLong 𝓘(ℝ, ℝ) f T (1 / 2) 2 ≠ riemBBLong 𝓘(ℝ, ℝ) f T (1 / 2) 2) ∧
    (riemBBShort 𝓘(ℝ, ℝ) f T 2 1 = 1 ∧ mfBBShort 𝓘(ℝ, ℝ) f T 2 1 = 1 ∧
      eucBBShort f 1 (1 - (2 : ℝ) • gradient f 1) = 1 ∧
      mfPrintedBBShort 𝓘(ℝ, ℝ) f T 2 1 = 3 / 4 ∧
      mfPrintedBBShort 𝓘(ℝ, ℝ) f T 2 1 ≠ mfBBShort 𝓘(ℝ, ℝ) f T 2 1) := by
  intro f T
  have hd : ∀ t : ℝ, HasDerivAt f t t := fun t ↦ by
    have h := ((hasDerivAt_id' t).fun_pow 2).const_mul (1 / 2 : ℝ); convert h using 1; ring
  have hg : ∀ t : ℝ, gradient f t = t := fun t ↦ gradient_real_eq (hd t)
  have hstep : ∀ x α : ℝ,
      Retraction.euclidean ℝ x ((-α) • mgradient 𝓘(ℝ, ℝ) f x) = x - α • x := fun x α ↦ by
    rw [Retraction.euclidean_apply, map_smul, fromTangentSpace_mgradient_eq_gradient, hg]; ring
  have h1 : riemBBLong 𝓘(ℝ, ℝ) f T (1 / 2) 2 = 1 := by
    rw [← eucBBLong_eq_riemBBLong]; dsimp only [eucBBLong]; rw [hg 2, hg _]; norm_num
  have h1m : mfBBLong 𝓘(ℝ, ℝ) f T (1 / 2) 2 = 1 :=
    (riemBBLong_eq_mfBBLong 𝓘(ℝ, ℝ) isIsometricVectorTransport_euclidean (1 / 2) 2).symm.trans h1
  have h1p : riemPrintedBBLong 𝓘(ℝ, ℝ) f T (1 / 2) 2 = 1 / 4 := by
    dsimp only [riemPrintedBBLong]
    rw [norm_mgrad_euc, inner_ts_eq, map_sub, VectorTransport.euclidean_apply,
      ContinuousLinearEquiv.apply_symm_apply, fromTangentSpace_mgradient_eq_gradient,
      fromTangentSpace_mgradient_eq_gradient, hstep, hg 2, hg _]; norm_num
  have h2 : riemBBShort 𝓘(ℝ, ℝ) f T 2 1 = 1 := by
    rw [← eucBBShort_eq_riemBBShort]; dsimp only [eucBBShort]; rw [hg 1, hg _]; norm_num
  have h2m : mfBBShort 𝓘(ℝ, ℝ) f T 2 1 = 1 :=
    (riemBBShort_eq_mfBBShort 𝓘(ℝ, ℝ) isIsometricVectorTransport_euclidean 2 1).symm.trans h2
  have h2p : mfPrintedBBShort 𝓘(ℝ, ℝ) f T 2 1 = 3 / 4 := by
    dsimp only [mfPrintedBBShort]
    rw [TauCeti.Manifold.mvfderiv_apply_mgradient, inner_mgrad_euc,
      fromTangentSpace_mgradient_eq_gradient, mvfderiv_euc_apply, mvfderiv_euc_apply,
      VectorTransport.euclidean_apply, ContinuousLinearEquiv.apply_symm_apply,
      fromTangentSpace_mgradient_eq_gradient, map_sub, map_smul,
      ContinuousLinearEquiv.apply_symm_apply, fromTangentSpace_mgradient_eq_gradient,
      hstep, fderiv_eq_inner_gradient, fderiv_eq_inner_gradient, hg 1, hg _]; norm_num
  refine ⟨⟨h1, h1m, (eucBBLong_eq_riemBBLong f (1 / 2) 2).trans h1, h1p, by linarith⟩,
    ⟨h2, h2m, (eucBBShort_eq_riemBBShort f 2 1).trans h2, h2p, by linarith⟩⟩
end BarzilaiBorwein

section BacktrackingSlope
section EuclideanSlope
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Euclidean backtracking line-search slope `⟪∇f(x + α d), d⟫`. -/
def eucSlope (f : E → ℝ) (α : ℝ) (x d : E) : ℝ := inner ℝ (gradient f (x + α • d)) d
/-- Chain-rule identity `deriv (fun t ↦ f (x + t • d)) α = eucSlope f α x d`. -/
theorem deriv_euc_line_eq_eucSlope {f : E → ℝ} {α : ℝ} {x d : E}
    (hf : DifferentiableAt ℝ f (x + α • d)) :
    deriv (fun t : ℝ ↦ f (x + t • d)) α = eucSlope f α x d := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d α := by
    simpa using ((hasDerivAt_id α).smul_const d).const_add x
  rw [← Function.comp_def f (fun t : ℝ ↦ x + t • d),
    (hf.hasFDerivAt.comp_hasDerivAt α hline).deriv, eucSlope, inner_gradient_left]
end EuclideanSlope

section ManifoldSlope
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
/-- Metric-free backtracking slope along a retraction and vector transport. -/
def mfSlope (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (α : ℝ) (x : M)
    (d : TangentSpace I x) : ℝ := mvfderiv I f (R x (α • d)) (T x (α • d) d)
/-- Derivative of `t ↦ f (R x (t • d))` at `α` equals `mfSlope` under `R.diffTransport`. -/
theorem deriv_retraction_line_eq_mfSlope (R : Retraction I M) {f : M → ℝ} {α : ℝ} {x : M}
    {d : TangentSpace I x} (hf : MDifferentiableAt I 𝓘(ℝ) f (R x (α • d))) :
    deriv (fun t : ℝ ↦ f (R x (t • d))) α = mfSlope I f R.diffTransport α x d :=
  deriv_comp_retraction_line R hf
section StrongSlope
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [∀ x : M, CompleteSpace (TangentSpace I x)]
/-- Strong-Hilbert Riemannian backtracking slope. -/
def strongRiemSlope (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (α : ℝ) (x : M)
    (d : TangentSpace I x) : ℝ := inner ℝ (strongMgradient I f (R x (α • d))) (T x (α • d) d)
/-- Equality of `strongRiemSlope` and `mfSlope`. -/
theorem strongRiemSlope_eq_mfSlope (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R)
    (α : ℝ) (x : M) (d : TangentSpace I x) : strongRiemSlope I f T α x d = mfSlope I f T α x d := by
  rw [strongRiemSlope, mfSlope, inner_strongMgradient]
end StrongSlope
section FiniteDimSlope
variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
/-- Finite-dimensional Riemannian backtracking slope. -/
def riemSlope (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (α : ℝ) (x : M)
    (d : TangentSpace I x) : ℝ := inner ℝ (mgradient I f (R x (α • d))) (T x (α • d) d)
/-- Equality of `riemSlope` and `mfSlope`. -/
theorem riemSlope_eq_mfSlope (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (α : ℝ)
    (x : M) (d : TangentSpace I x) : riemSlope I f T α x d = mfSlope I f T α x d := by
  rw [riemSlope, mfSlope, TauCeti.Manifold.inner_mgradient]
/-- Derivative of `t ↦ f (R x (t • d))` at `α` equals `riemSlope` under `R.diffTransport`. -/
theorem deriv_retraction_line_eq_riemSlope (R : Retraction I M) {f : M → ℝ} {α : ℝ} {x : M}
    {d : TangentSpace I x} (hf : MDifferentiableAt I 𝓘(ℝ) f (R x (α • d))) :
    deriv (fun t : ℝ ↦ f (R x (t • d))) α = riemSlope I f R.diffTransport α x d := by
  rw [riemSlope_eq_mfSlope, deriv_retraction_line_eq_mfSlope]; exact hf
end FiniteDimSlope
end ManifoldSlope

/-- Equality of `eucSlope` and `strongRiemSlope` on any real Hilbert space. -/
theorem eucSlope_eq_strongRiemSlope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (α : ℝ) (x d : E) :
    eucSlope f α x d = strongRiemSlope 𝓘(ℝ, E) f (VectorTransport.euclidean E) α x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) := by
  rw [eucSlope, strongRiemSlope, inner_strongMgrad_euc, VectorTransport.euclidean_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, euc_step_eq]
/-- Equality of `eucSlope` and `riemSlope` in finite dimensions. -/
theorem eucSlope_eq_riemSlope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] (f : E → ℝ) (α : ℝ) (x d : E) :
    eucSlope f α x d = riemSlope 𝓘(ℝ, E) f (VectorTransport.euclidean E) α x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d) := by
  rw [eucSlope_eq_strongRiemSlope, strongRiemSlope, riemSlope, strongMgradient_eq_mgradient]
end BacktrackingSlope
end StepSizeStrategies

/-! ### 3. Riemannian Conjugate Gradient -/

section RiemannianCG
section EuclideanCGParams
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Euclidean Hestenes–Stiefel conjugate gradient parameter. -/
def eucHS (g g' d : E) : ℝ := inner ℝ g' (g' - g) / inner ℝ d (g' - g)
/-- Euclidean Fletcher–Reeves conjugate gradient parameter. -/
def eucFR (g g' : E) : ℝ := ‖g'‖ ^ 2 / ‖g‖ ^ 2
/-- Inverted-ratio Euclidean Fletcher–Reeves variant `‖g‖ ^ 2 / ‖g'‖ ^ 2`. -/
def eucPrintedFR (g g' : E) : ℝ := ‖g‖ ^ 2 / ‖g'‖ ^ 2
/-- Euclidean Polak–Ribière–Polyak conjugate gradient parameter. -/
def eucPRP (g g' : E) : ℝ := inner ℝ g' (g' - g) / ‖g‖ ^ 2
/-- Euclidean Dai–Yuan conjugate gradient parameter. -/
def eucDY (g g' d : E) : ℝ := ‖g'‖ ^ 2 / inner ℝ d (g' - g)
/-- Previous-gradient numerator Euclidean Dai–Yuan variant `‖g‖ ^ 2 / ⟪d, g' - g⟫`. -/
def eucPrintedDY (g g' d : E) : ℝ := ‖g‖ ^ 2 / inner ℝ d (g' - g)
end EuclideanCGParams

section ManifoldCG
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Euclidean conjugate gradient direction update `-g' + β • d`. -/
def eucCGDirection (g' : E) (β : ℝ) (d : E) : E := -g' + β • d
/-- Riemannian conjugate gradient direction update `-g' + β • T x v d`. -/
def rcgDirection {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {R : Retraction I M} (T : VectorTransport R) (x : M) (v d : TangentSpace I x)
    (g' : TangentSpace I (R x v)) (β : ℝ) : TangentSpace I (R x v) := -g' + β • T x v d
/-- Euclidean specialization of `rcgDirection`. -/
theorem rcgDirection_eq_euc (x v g' d : E) (β : ℝ) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) _ (rcgDirection (VectorTransport.euclidean E) x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) _).symm g') β) = eucCGDirection g' β d := by
  simp [rcgDirection, eucCGDirection]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
/-- Metric-free Fletcher–Reeves conjugate gradient parameter. -/
def mfFR (f : M → ℝ) (x x' : M) (g : TangentSpace I x) (g' : TangentSpace I x') : ℝ :=
  mvfderiv I f x' g' / mvfderiv I f x g
/-- Inverted-ratio metric-free Fletcher–Reeves variant. -/
def mfPrintedFR (f : M → ℝ) (x x' : M) (g : TangentSpace I x) (g' : TangentSpace I x') : ℝ :=
  mvfderiv I f x g / mvfderiv I f x' g'
/-- Riemannian Fletcher–Reeves conjugate gradient parameter. -/
def riemFR [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (x x' : M) (g : TangentSpace I x)
    (g' : TangentSpace I x') : ℝ := ‖g'‖ ^ 2 / ‖g‖ ^ 2
/-- Inverted-ratio Riemannian Fletcher–Reeves variant. -/
def riemPrintedFR [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (x x' : M)
    (g : TangentSpace I x) (g' : TangentSpace I x') : ℝ := ‖g‖ ^ 2 / ‖g'‖ ^ 2
/-- Strong-Hilbert equality of `riemFR` and `mfFR` for `strongMgradient`. -/
theorem riemFR_strongMgradient_eq_mfFR [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [∀ y : M, CompleteSpace (TangentSpace I y)] (f : M → ℝ) (x x' : M) :
    riemFR x x' (strongMgradient I f x) (strongMgradient I f x') =
      mfFR f x x' (strongMgradient I f x) (strongMgradient I f x') := by
  simp only [riemFR, mfFR, mvfderiv_apply_strongMgradient]
variable [IsManifold I 1 M]
/-- Metric-free Hestenes–Stiefel conjugate gradient parameter. -/
def mfHS (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (x : M) (v g d : TangentSpace I x)
    (g' : TangentSpace I (R x v)) : ℝ :=
  mvfderiv I f (R x v) (g' - T x v g) / (mvfderiv I f (R x v) (T x v d) - mvfderiv I f x d)
/-- Metric-free Polak–Ribière–Polyak conjugate gradient parameter. -/
def mfPRP (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (x : M) (v g : TangentSpace I x)
    (g' : TangentSpace I (R x v)) : ℝ := mvfderiv I f (R x v) (g' - T x v g) / mvfderiv I f x g
/-- Metric-free Dai–Yuan conjugate gradient parameter. -/
def mfDY (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (x : M) (v d : TangentSpace I x)
    (g' : TangentSpace I (R x v)) : ℝ :=
  mvfderiv I f (R x v) g' / (mvfderiv I f (R x v) (T x v d) - mvfderiv I f x d)
/-- Previous-gradient numerator metric-free Dai–Yuan variant. -/
def mfPrintedDY (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (x : M)
    (v g d : TangentSpace I x) : ℝ :=
  mvfderiv I f x g / (mvfderiv I f (R x v) (T x v d) - mvfderiv I f x d)
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
/-- Riemannian Hestenes–Stiefel conjugate gradient parameter. -/
def riemHS {R : Retraction I M} (T : VectorTransport R) (x : M) (v g d : TangentSpace I x)
    (g' : TangentSpace I (R x v)) : ℝ :=
  inner ℝ g' (g' - T x v g) / (inner ℝ g' (T x v d) - inner ℝ g d)
/-- Riemannian Polak–Ribière–Polyak conjugate gradient parameter. -/
def riemPRP {R : Retraction I M} (T : VectorTransport R) (x : M) (v g : TangentSpace I x)
    (g' : TangentSpace I (R x v)) : ℝ := inner ℝ g' (g' - T x v g) / ‖g‖ ^ 2
/-- Riemannian Dai–Yuan conjugate gradient parameter. -/
def riemDY {R : Retraction I M} (T : VectorTransport R) (x : M) (v g d : TangentSpace I x)
    (g' : TangentSpace I (R x v)) : ℝ := ‖g'‖ ^ 2 / (inner ℝ g' (T x v d) - inner ℝ g d)
/-- Previous-gradient numerator Riemannian Dai–Yuan variant. -/
def riemPrintedDY {R : Retraction I M} (T : VectorTransport R) (x : M) (v g d : TangentSpace I x)
    (g' : TangentSpace I (R x v)) : ℝ := ‖g‖ ^ 2 / (inner ℝ g' (T x v d) - inner ℝ g d)
/-- Isometric vector transports equate `riemHS` with its unsplit denominator form. -/
theorem riemHS_eq_unsplit_of_isIsometric {R : Retraction I M} {T : VectorTransport R}
    (hT : IsIsometricVectorTransport T) (x : M) (v g d : TangentSpace I x)
    (g' : TangentSpace I (R x v)) :
    riemHS T x v g d g' = inner ℝ g' (g' - T x v g) / inner ℝ (g' - T x v g) (T x v d) := by
  rw [riemHS, ← riemSplitPairing_apply, ← riemDiffPairing_eq_riemSplitPairing hT,
    riemDiffPairing_apply]
/-- Isometric vector transports equate `riemDY` with its unsplit denominator form. -/
theorem riemDY_eq_unsplit_of_isIsometric {R : Retraction I M} {T : VectorTransport R}
    (hT : IsIsometricVectorTransport T) (x : M) (v g d : TangentSpace I x)
    (g' : TangentSpace I (R x v)) :
    riemDY T x v g d g' = ‖g'‖ ^ 2 / inner ℝ (g' - T x v g) (T x v d) := by
  rw [riemDY, ← riemSplitPairing_apply, ← riemDiffPairing_eq_riemSplitPairing hT,
    riemDiffPairing_apply]
section StrongCG
variable [∀ y : M, CompleteSpace (TangentSpace I y)]
/-- Strong-Hilbert equality of `riemHS` and `mfHS` for `strongMgradient`. -/
theorem riemHS_strongMgradient_eq_mfHS (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R)
    (x : M) (v d : TangentSpace I x) :
    riemHS T x v (strongMgradient I f x) d (strongMgradient I f (R x v)) =
      mfHS f T x v (strongMgradient I f x) d (strongMgradient I f (R x v)) := by
  simp only [riemHS, mfHS, inner_strongMgradient]
/-- Strong-Hilbert equality of `riemPRP` and `mfPRP` for `strongMgradient`. -/
theorem riemPRP_strongMgradient_eq_mfPRP (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R)
    (x : M) (v : TangentSpace I x) :
    riemPRP T x v (strongMgradient I f x) (strongMgradient I f (R x v)) =
      mfPRP f T x v (strongMgradient I f x) (strongMgradient I f (R x v)) := by
  simp only [riemPRP, mfPRP, inner_strongMgradient, mvfderiv_apply_strongMgradient]
/-- Strong-Hilbert equality of `riemDY` and `mfDY` for `strongMgradient`. -/
theorem riemDY_strongMgradient_eq_mfDY (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R)
    (x : M) (v d : TangentSpace I x) :
    riemDY T x v (strongMgradient I f x) d (strongMgradient I f (R x v)) =
      mfDY f T x v d (strongMgradient I f (R x v)) := by
  simp only [riemDY, mfDY, mvfderiv_apply_strongMgradient, inner_strongMgradient]
end StrongCG
variable [FiniteDimensional ℝ E]
/-- Finite-dimensional equality of `riemHS` and `mfHS`. -/
theorem riemHS_eq_mfHS (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (x : M)
    (v d : TangentSpace I x) : riemHS T x v (mgradient I f x) d (mgradient I f (R x v)) =
      mfHS f T x v (mgradient I f x) d (mgradient I f (R x v)) := by
  simp only [riemHS, mfHS, TauCeti.Manifold.inner_mgradient]
/-- Finite-dimensional equality of `riemFR` and `mfFR`. -/
theorem riemFR_eq_mfFR (f : M → ℝ) (x x' : M) : riemFR x x' (mgradient I f x) (mgradient I f x') =
    mfFR f x x' (mgradient I f x) (mgradient I f x') := by
  simp only [riemFR, mfFR, mvfderiv_mgradient_eq_norm_sq]
/-- Finite-dimensional equality of `riemPrintedFR` and `mfPrintedFR`. -/
theorem riemPrintedFR_eq_mfPrintedFR (f : M → ℝ) (x x' : M) :
    riemPrintedFR x x' (mgradient I f x) (mgradient I f x') =
      mfPrintedFR f x x' (mgradient I f x) (mgradient I f x') := by
  simp only [riemPrintedFR, mfPrintedFR, mvfderiv_mgradient_eq_norm_sq]
/-- Finite-dimensional equality of `riemPRP` and `mfPRP`. -/
theorem riemPRP_eq_mfPRP (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (x : M)
    (v : TangentSpace I x) : riemPRP T x v (mgradient I f x) (mgradient I f (R x v)) =
      mfPRP f T x v (mgradient I f x) (mgradient I f (R x v)) := by
  simp only [riemPRP, mfPRP, TauCeti.Manifold.inner_mgradient, mvfderiv_mgradient_eq_norm_sq]
/-- Finite-dimensional equality of `riemDY` and `mfDY`. -/
theorem riemDY_eq_mfDY (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (x : M)
    (v d : TangentSpace I x) : riemDY T x v (mgradient I f x) d (mgradient I f (R x v)) =
      mfDY f T x v d (mgradient I f (R x v)) := by
  simp only [riemDY, mfDY, mvfderiv_mgradient_eq_norm_sq, TauCeti.Manifold.inner_mgradient]
/-- Finite-dimensional equality of `riemPrintedDY` and `mfPrintedDY`. -/
theorem riemPrintedDY_eq_mfPrintedDY (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R)
    (x : M) (v d : TangentSpace I x) : riemPrintedDY T x v (mgradient I f x) d
      (mgradient I f (R x v)) = mfPrintedDY f T x v (mgradient I f x) d := by
  simp only [riemPrintedDY, mfPrintedDY, mvfderiv_mgradient_eq_norm_sq,
    TauCeti.Manifold.inner_mgradient]
end ManifoldCG

/-- Euclidean specialization of `riemHS`, `riemFR`, `riemPRP`, `riemDY`, and printed variants. -/
theorem eucCGParams_eq_riem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v g d g' : E) :
    let v₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
    let g₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm g
    let d₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm d
    let x' := Retraction.euclidean E x v₀
    let g'₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x').symm g'
    eucHS g g' d = riemHS (VectorTransport.euclidean E) x v₀ g₀ d₀ g'₀ ∧
      eucFR g g' = riemFR x x' g₀ g'₀ ∧ eucPrintedFR g g' = riemPrintedFR x x' g₀ g'₀ ∧
      eucPRP g g' = riemPRP (VectorTransport.euclidean E) x v₀ g₀ g'₀ ∧
      eucDY g g' d = riemDY (VectorTransport.euclidean E) x v₀ g₀ d₀ g'₀ ∧
      eucPrintedDY g g' d = riemPrintedDY (VectorTransport.euclidean E) x v₀ g₀ d₀ g'₀ := by
  intro v₀ g₀ d₀ x' g'₀
  have hden : inner ℝ d (g' - g) =
      inner ℝ g'₀ (VectorTransport.euclidean E x v₀ d₀) - inner ℝ g₀ d₀ := by
    rw [real_inner_comm, inner_sub_left, VectorTransport.euclidean_apply]; rfl
  have hnum : inner ℝ g' (g' - g) = inner ℝ g'₀ (g'₀ - VectorTransport.euclidean E x v₀ g₀) := by
    rw [VectorTransport.euclidean_apply, ← map_sub]; rfl
  have hnorm : ∀ (y u : E), ‖(NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u‖ = ‖u‖ := fun y u ↦ by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl
  dsimp only [v₀, g₀, d₀, x', g'₀]
  refine ⟨by rw [eucHS, riemHS, hnum, hden], by simp only [eucFR, riemFR, hnorm],
    by simp only [eucPrintedFR, riemPrintedFR, hnorm], by rw [eucPRP, riemPRP, hnum, hnorm],
    by rw [eucDY, riemDY, hden, hnorm], by rw [eucPrintedDY, riemPrintedDY, hden, hnorm]⟩

/-- Hybrid conjugate gradient parameter `max (min βA βB) 0`. -/
def hybridCGParam (βA βB : ℝ) : ℝ := max (min βA βB) 0
/-- Nonnegativity of `hybridCGParam`. -/
theorem hybridCGParam_nonneg (βA βB : ℝ) : 0 ≤ hybridCGParam βA βB := le_max_right _ _
/-- Strong-Hilbert metric-free equivalence for HS–DY and FR–PRP hybrid parameters. -/
theorem hybridCGParam_strongMgradient_eq_mf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [∀ y : M, CompleteSpace (TangentSpace I y)]
    (f : M → ℝ) {R : Retraction I M} (T : VectorTransport R) (x : M) (v d : TangentSpace I x) :
    hybridCGParam (riemHS T x v (strongMgradient I f x) d (strongMgradient I f (R x v)))
        (riemDY T x v (strongMgradient I f x) d (strongMgradient I f (R x v))) =
      hybridCGParam (mfHS f T x v (strongMgradient I f x) d (strongMgradient I f (R x v)))
        (mfDY f T x v d (strongMgradient I f (R x v))) ∧
    hybridCGParam (riemFR x (R x v) (strongMgradient I f x) (strongMgradient I f (R x v)))
        (riemPRP T x v (strongMgradient I f x) (strongMgradient I f (R x v))) =
      hybridCGParam (mfFR f x (R x v) (strongMgradient I f x) (strongMgradient I f (R x v)))
        (mfPRP f T x v (strongMgradient I f x) (strongMgradient I f (R x v))) := by
  rw [riemHS_strongMgradient_eq_mfHS, riemDY_strongMgradient_eq_mfDY,
    riemFR_strongMgradient_eq_mfFR, riemPRP_strongMgradient_eq_mfPRP]; exact ⟨rfl, rfl⟩
/-- Metric-free equivalence for HS–DY and FR–PRP hybrid conjugate gradient parameters. -/
theorem hybridCGParam_riem_eq_mf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (f : M → ℝ) {R : Retraction I M}
    (T : VectorTransport R) (x : M) (v d : TangentSpace I x) :
    hybridCGParam (riemHS T x v (mgradient I f x) d (mgradient I f (R x v)))
        (riemDY T x v (mgradient I f x) d (mgradient I f (R x v))) =
      hybridCGParam (mfHS f T x v (mgradient I f x) d (mgradient I f (R x v)))
        (mfDY f T x v d (mgradient I f (R x v))) ∧
    hybridCGParam (riemFR x (R x v) (mgradient I f x) (mgradient I f (R x v)))
        (riemPRP T x v (mgradient I f x) (mgradient I f (R x v))) =
      hybridCGParam (mfFR f x (R x v) (mgradient I f x) (mgradient I f (R x v)))
        (mfPRP f T x v (mgradient I f x) (mgradient I f (R x v))) := by
  rw [riemHS_eq_mfHS, riemDY_eq_mfDY, riemFR_eq_mfFR, riemPRP_eq_mfPRP]; exact ⟨rfl, rfl⟩
/-- Scalar witness (`g = 1, g' = 2, d = 1`) showing `eucPrintedFR = 1 / 4 ≠ 4 = eucFR` and
`eucPrintedDY = 1 ≠ 4 = eucDY`. -/
theorem printedFR_DY_erratum :
    eucPrintedFR (1 : ℝ) 2 = 1 / 4 ∧ eucFR (1 : ℝ) 2 = 4 ∧
      eucPrintedFR (1 : ℝ) 2 ≠ eucFR (1 : ℝ) 2 ∧ eucPrintedDY (1 : ℝ) 2 1 = 1 ∧
      eucDY (1 : ℝ) 2 1 = 4 ∧ eucPrintedDY (1 : ℝ) 2 1 ≠ eucDY (1 : ℝ) 2 1 := by
  simp only [eucPrintedFR, eucFR, eucPrintedDY, eucDY]; norm_num
end RiemannianCG
end Papers.arxiv_2606_09465
end
