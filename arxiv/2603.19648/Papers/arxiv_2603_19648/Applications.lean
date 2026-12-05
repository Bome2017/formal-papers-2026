module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, Anuj Yadav, Ayfer Ozgur,
   Nicholas Bambos, "Heavy-Tailed and Long-Range Dependent Noise in Stochastic Approximation: A
   Finite-Time Analysis", arXiv:2603.19648 (v1), https://arxiv.org/abs/2603.19648. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19648.Standard
public import Papers.arxiv_2603_19648.HeavyTailed
public import Papers.arxiv_2603_19648.LongRangeDependent
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.GameTheory.ConcaveGame
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Applications to SGD and Gradient Play in Strongly Monotone Games (Section 5)

Finite-time convergence guarantees from Theorems 1, 2, and 3 applied to the two stochastic
approximation applications of Section 5:

1. **SGD for strongly convex smooth optimization** (`\label{sec:applications}` §5.1):
   under `m`-strong convexity and `L`-smoothness (`L`-Lipschitz gradient), `∇ g` satisfies
   `IsStronglyMonotoneLipschitz grad m L`, admits a unique global minimizer `x^*`, and the SGD
   iterates satisfy finite-time error bounds under martingale-difference, heavy-tailed, and LRD
   gradient noise.
2. **Gradient play in strongly monotone games** (`\label{sec:applications}` §5.2):
   the joint gradient ascent iteration `\boldx_{k+1} = \boldx_k + β_k (H(\boldx_k) + η_k)` reduces
   to `saIter` on `weightedNegPseudogradient (fun _ ↦ 1) u = -H` with negated noise `-η_k`,
   admits a unique pure Nash equilibrium under diagonal strong concavity and smoothness, and
   satisfies the same finite-time bounds under all three noise models.

## Main declarations

* `Papers.arxiv_2603_19648.sgdIter`: SGD iterate sequence `x_{k+1} = x_k - β_k (∇g(x_k) + η_k)`.
* `Papers.arxiv_2603_19648.isStronglyMonotoneLipschitz_of_strongConvexOn`,
  `Papers.arxiv_2603_19648.convexOn_of_strongConvexOn_hasGradientAt`,
  `Papers.arxiv_2603_19648.isMinOn_iff_gradient_eq_zero_of_strongConvexOn`,
  `Papers.arxiv_2603_19648.existsUnique_isMinOn_of_strongConvexOn_lipschitz`: optimization
  bridge from `StrongConvexOn` and Lipschitz gradient to `IsStronglyMonotoneLipschitz`.
* `Papers.arxiv_2603_19648.sgd_standard_mse_bound`,
  `Papers.arxiv_2603_19648.sgd_heavy_rpow_bound`,
  `Papers.arxiv_2603_19648.sgd_heavy_mean_norm_bound`,
  `Papers.arxiv_2603_19648.sgd_lrd_mse_bound`: finite-time SGD convergence theorems.
* `Papers.arxiv_2603_19648.gameGradientOp`, `Papers.arxiv_2603_19648.gradientPlayIter`,
  `Papers.arxiv_2603_19648.gradientPlayIter_eq_saIter`: gradient play operator and SA
  reduction.
* `Papers.arxiv_2603_19648.isStronglyMonotoneLipschitz_weightedNegPseudogradient`,
  `Papers.arxiv_2603_19648.isNashEquilibrium_iff_weightedNegPseudogradient_eq_zero`,
  `Papers.arxiv_2603_19648.existsUnique_isNashEquilibrium_of_isDiagonallyStronglyConcaveOn`:
  equilibrium-to-root bridge for diagonally strongly concave smooth games.
* `Papers.arxiv_2603_19648.gradientPlay_standard_mse_bound`,
  `Papers.arxiv_2603_19648.gradientPlay_heavy_rpow_bound`,
  `Papers.arxiv_2603_19648.gradientPlay_heavy_mean_norm_bound`,
  `Papers.arxiv_2603_19648.gradientPlay_lrd_mse_bound`: finite-time gradient play convergence.

## Source correspondence

* Section 5.1 (`main.tex:307-317`, `arXiv:2603.19648v1`): `sgdIter`, `sgd_*_bound`.
* Section 5.2 (`main.tex:388-423`, `arXiv:2603.19648v1`): `gameGradientOp`,
  `gradientPlayIter`, `gradientPlay_*_bound`.
-/

public section

namespace Papers.arxiv_2603_19648

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

/-! ### Section 5.1: SGD for Strongly Convex Optimization -/

section SGDApplication

open PaperLib.Optimization.FirstOrder

/-- Stochastic gradient descent iteration `x_{k+1} = x_k - β_k (grad x_k + η_k)`. -/
noncomputable def sgdIter {H : Type*} [AddCommGroup H] [Module ℝ H]
    (grad : H → H) (β K₀ : ℝ) (η : ℕ → H) (x₀ : H) : ℕ → H :=
  saIter grad β K₀ η x₀

/-- Definitional equality for `sgdIter`. -/
theorem sgdIter_def {H : Type*} [AddCommGroup H] [Module ℝ H]
    (grad : H → H) (β K₀ : ℝ) (η : ℕ → H) (x₀ : H) :
    sgdIter grad β K₀ η x₀ = saIter grad β K₀ η x₀ := by rfl

/-- Initial iterate `sgdIter grad β K₀ η x₀ 0 = x₀`. -/
@[simp, grind =]
theorem sgdIter_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    (grad : H → H) (β K₀ : ℝ) (η : ℕ → H) (x₀ : H) :
    sgdIter grad β K₀ η x₀ 0 = x₀ := by
  rw [sgdIter_def, saIter_zero]

/-- One-step SGD recursion `sgdIter grad β K₀ η x₀ (k + 1)`. -/
@[simp, grind =]
theorem sgdIter_succ {H : Type*} [AddCommGroup H] [Module ℝ H]
    (grad : H → H) (β K₀ : ℝ) (η : ℕ → H) (x₀ : H) (k : ℕ) :
    sgdIter grad β K₀ η x₀ (k + 1) =
      sgdIter grad β K₀ η x₀ k -
        saStepSize β K₀ k • (grad (sgdIter grad β K₀ η x₀ k) + η k) := by
  rw [sgdIter_def, saIter_succ]

/-- An `m`-strongly convex differentiable function `g` with `L`-Lipschitz gradient satisfies
`IsStronglyMonotoneLipschitz grad m L`. -/
theorem isStronglyMonotoneLipschitz_of_strongConvexOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : H → ℝ} {grad : H → H} {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hg : StrongConvexOn Set.univ m g) (hgrad : ∀ x, HasGradientAt g (grad x) x)
    (hlip : ∀ x y : H, ‖grad x - grad y‖ ≤ L * ‖x - y‖) :
    IsStronglyMonotoneLipschitz grad m L := by
  have hmono :=
    (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun x _ ↦ hgrad x)).mp hg
  rw [isStronglyMonotoneLipschitz_iff]
  refine ⟨hm, hL, fun x₁ x₂ ↦ ?_, hlip⟩
  exact hmono x₂ trivial x₁ trivial

/-- Any differentiable `m`-strongly convex function on `Set.univ` with `0 ≤ m` is convex on
`Set.univ`. -/
theorem convexOn_of_strongConvexOn_hasGradientAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : H → ℝ} {grad : H → H} {m : ℝ} (hm : 0 ≤ m)
    (hg : StrongConvexOn Set.univ m g) (hgrad : ∀ x, HasGradientAt g (grad x) x) :
    ConvexOn ℝ Set.univ g := by
  have hmono :=
    (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      (fun x _ ↦ hgrad x)).mp hg
  exact (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    (fun x _ ↦ hgrad x)).mpr fun x _ y _ ↦
    (mul_nonneg hm (sq_nonneg ‖y - x‖)).trans (hmono x trivial y trivial)

/-- For a differentiable `m`-strongly convex function (`0 ≤ m`), global minimization on `Set.univ`
is equivalent to vanishing of the gradient. -/
theorem isMinOn_iff_gradient_eq_zero_of_strongConvexOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : H → ℝ} {grad : H → H} {m : ℝ} (hm : 0 ≤ m)
    (hg : StrongConvexOn Set.univ m g) (hgrad : ∀ x, HasGradientAt g (grad x) x) (x : H) :
    IsMinOn g Set.univ x ↔ grad x = 0 :=
  isMinOn_iff_gradient_eq_zero_of_convexOn
    (convexOn_of_strongConvexOn_hasGradientAt hm hg hgrad) hgrad x

/-- Existence and uniqueness of the global minimizer of a differentiable `m`-strongly convex
`L`-smooth function on a nontrivial Hilbert space. -/
theorem existsUnique_isMinOn_of_strongConvexOn_lipschitz {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {g : H → ℝ} {grad : H → H} {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hg : StrongConvexOn Set.univ m g) (hgrad : ∀ x, HasGradientAt g (grad x) x)
    (hlip : ∀ x y : H, ‖grad x - grad y‖ ≤ L * ‖x - y‖) :
    ∃! xStar : H, IsMinOn g Set.univ xStar := by
  obtain ⟨xStar, hroot, huniq⟩ := existsUnique_zero_of_isStronglyMonotoneLipschitz
    (isStronglyMonotoneLipschitz_of_strongConvexOn hm hL hg hgrad hlip)
  have hiff := isMinOn_iff_gradient_eq_zero_of_strongConvexOn hm.le hg hgrad
  exact ⟨xStar, (hiff xStar).mpr hroot, fun y hy ↦ huniq y ((hiff y).mp hy)⟩

/-- SGD mean-square error bound under bounded second-moment martingale-difference noise
(Theorem 1 applied to Section 5.1). -/
theorem sgd_standard_mse_bound {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : H → ℝ} {grad : H → H} {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hg : StrongConvexOn Set.univ m g) (hgrad : ∀ x, HasGradientAt g (grad x) x)
    (hlip : ∀ x y : H, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    {η : ℕ → Ω → H} {σ : ℝ} (hη : IsBoundedSecondMomentMDS η ℱ P σ)
    {x₀ xStar : H} (hmin : IsMinOn g Set.univ xStar) {β K₀ : ℝ}
    (hβ : constC1 m ≤ β) (hK₀ : constC2 β m L ≤ K₀) (k : ℕ) :
    ∫ ω, ‖sgdIter grad β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ 2 ∂P ≤
      constC3 x₀ xStar β K₀ m σ / ((k : ℝ) + K₀) := by
  have hF := isStronglyMonotoneLipschitz_of_strongConvexOn hm hL hg hgrad hlip
  have hroot := (isMinOn_iff_gradient_eq_zero_of_strongConvexOn hm.le hg hgrad xStar).mp hmin
  simpa only [sgdIter_def] using sa_standard_mse_bound hF hη hroot hβ hK₀ k

/-- SGD `L^p` error bound under heavy-tailed gradient noise (Theorem 2 applied to Section 5.1). -/
theorem sgd_heavy_rpow_bound {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω}
    {g : H → ℝ} {grad : H → H} {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hg : StrongConvexOn Set.univ m g) (hgrad : ∀ x, HasGradientAt g (grad x) x)
    (hlip : ∀ x y : H, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    {η : ℕ → Ω → H} {p σ : ℝ} (hη : IsHeavyTailedNoise η P p σ)
    {β K₀ : ℝ} (hβ : constC4 p m L ≤ β) (hK₀ : constC5 β m L ≤ K₀)
    (x₀ : H) {xStar : H} (hmin : IsMinOn g Set.univ xStar) (k : ℕ) :
    ∫ ω, ‖sgdIter grad β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ p ∂P ≤
      constC6 x₀ xStar p β K₀ m L σ / ((k : ℝ) + K₀) ^ (p - 1) := by
  have hF := isStronglyMonotoneLipschitz_of_strongConvexOn hm hL hg hgrad hlip
  have hroot := (isMinOn_iff_gradient_eq_zero_of_strongConvexOn hm.le hg hgrad xStar).mp hmin
  simpa only [sgdIter_def] using sa_heavy_rpow_bound hF hη hβ hK₀ x₀ hroot k

/-- SGD `L^1` error bound under heavy-tailed gradient noise (Jensen corollary of Theorem 2
applied to Section 5.1). -/
theorem sgd_heavy_mean_norm_bound {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω}
    {g : H → ℝ} {grad : H → H} {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hg : StrongConvexOn Set.univ m g) (hgrad : ∀ x, HasGradientAt g (grad x) x)
    (hlip : ∀ x y : H, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    {η : ℕ → Ω → H} {p σ : ℝ} (hη : IsHeavyTailedNoise η P p σ)
    {β K₀ : ℝ} (hβ : constC4 p m L ≤ β) (hK₀ : constC5 β m L ≤ K₀)
    (x₀ : H) {xStar : H} (hmin : IsMinOn g Set.univ xStar) (k : ℕ) :
    ∫ ω, ‖sgdIter grad β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ∂P ≤
      (constC6 x₀ xStar p β K₀ m L σ) ^ (1 / p) / ((k : ℝ) + K₀) ^ ((p - 1) / p) := by
  have hF := isStronglyMonotoneLipschitz_of_strongConvexOn hm hL hg hgrad hlip
  have hroot := (isMinOn_iff_gradient_eq_zero_of_strongConvexOn hm.le hg hgrad xStar).mp hmin
  simpa only [sgdIter_def] using sa_heavy_mean_norm_bound hF hη hβ hK₀ x₀ hroot k

/-- SGD mean-square error bound under long-range dependent gradient noise (Theorem 3 applied to
Section 5.1). -/
theorem sgd_lrd_mse_bound {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : H → ℝ} {grad : H → H} {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hg : StrongConvexOn Set.univ m g) (hgrad : ∀ x, HasGradientAt g (grad x) x)
    (hlip : ∀ x y : H, ‖grad x - grad y‖ ≤ L * ‖x - y‖)
    {η : ℕ → Ω → H} {σ δ : ℝ} (hη : IsLRDNoise η P σ δ)
    {β K₀ : ℝ} (hβ : constC7 δ m L ≤ β) (hK₀ : constC8 β m L ≤ K₀)
    (x₀ : H) {xStar : H} (hmin : IsMinOn g Set.univ xStar) (k : ℕ) :
    ∫ ω, ‖sgdIter grad β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ 2 ∂P ≤
      constC9 x₀ xStar δ β K₀ m L σ / ((k : ℝ) + K₀) ^ δ := by
  have hF := isStronglyMonotoneLipschitz_of_strongConvexOn hm hL hg hgrad hlip
  have hroot := (isMinOn_iff_gradient_eq_zero_of_strongConvexOn hm.le hg hgrad xStar).mp hmin
  simpa only [sgdIter_def] using sa_lrd_mse_bound hF hη hβ hK₀ x₀ hroot k

end SGDApplication

/-! ### Noise Negation Preservation -/

section NoiseNegation

/-- Pointwise negation preserves `IsBoundedSecondMomentMDS`. -/
theorem IsBoundedSecondMomentMDS.neg {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {η : ℕ → Ω → H} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {σ : ℝ}
    (hη : IsBoundedSecondMomentMDS η ℱ P σ) :
    IsBoundedSecondMomentMDS (fun k ω ↦ -η k ω) ℱ P σ := by
  rcases isBoundedSecondMomentMDS_iff.mp hη with ⟨hmds, hL2, hce⟩
  rw [isBoundedSecondMomentMDS_iff]
  refine ⟨hmds.neg, fun k ↦ (hL2 k).neg, fun k ↦ ?_⟩
  simpa only [norm_neg] using hce k

/-- Pointwise negation preserves `IsHeavyTailedNoise`. -/
theorem IsHeavyTailedNoise.neg {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace H] [NormedAddCommGroup H] [NormedSpace ℝ H] [BorelSpace H]
    {η : ℕ → Ω → H} {P : Measure Ω} {p σ : ℝ}
    (hη : IsHeavyTailedNoise η P p σ) :
    IsHeavyTailedNoise (fun k ω ↦ -η k ω) P p σ := by
  rcases isHeavyTailedNoise_iff.mp hη with ⟨hp₁, hp₂, hσ, hindep, hmeas, hmean, hinf, hmom⟩
  rw [isHeavyTailedNoise_iff]
  refine ⟨hp₁, hp₂, hσ, hindep.comp (fun _ x ↦ -x) fun _ ↦ continuous_neg.measurable,
    fun k ↦ (hmeas k).neg, fun k ↦ by rw [integral_neg, hmean k, neg_zero],
    fun k ↦ by simpa only [nnNorm_neg] using hinf k,
    fun k ↦ by simpa only [norm_neg] using hmom k⟩

/-- Pointwise negation preserves `IsLRDNoise`. -/
theorem IsLRDNoise.neg {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {η : ℕ → Ω → H} {P : Measure Ω} {σ δ : ℝ}
    (hη : IsLRDNoise η P σ δ) :
    IsLRDNoise (fun k ω ↦ -η k ω) P σ δ := by
  rcases isLRDNoise_iff.mp hη with ⟨hσ, hδ₀, hδ₁, hL2, hmean, hcov, hnsum, hbd⟩
  have heq : ∀ h : ℕ, innerAutocov (fun k ω ↦ -η k ω) P h = innerAutocov η P h := fun h ↦ by
    simp only [innerAutocov_apply, inner_neg_neg]
  rw [isLRDNoise_iff]
  refine ⟨hσ, hδ₀, hδ₁, fun k ↦ (hL2 k).neg,
    fun k ↦ by rw [integral_neg, hmean k, neg_zero],
    fun i j hij ↦ by simp_rw [inner_neg_neg, heq]; exact hcov i j hij,
    by simpa only [heq] using hnsum,
    fun h ↦ by simpa only [heq] using hbd h⟩

end NoiseNegation

/-! ### Section 5.2: Gradient Play in Strongly Monotone Games -/

section GradientPlayApplication

/-- The joint utility gradient operator
`H(x) = (∇_{x^(1)} u_1(x), ..., ∇_{x^(N)} u_N(x))`
`= -weightedNegPseudogradient (fun _ ↦ 1) u x`. -/
noncomputable def gameGradientOp {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (u : ι → (∀ j, E j) → ℝ) (x : PiLp 2 E) : PiLp 2 E :=
  -(GameTheory.weightedNegPseudogradient (fun _ ↦ 1) u x)

/-- Definitional equality for `gameGradientOp`. -/
theorem gameGradientOp_def {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (u : ι → (∀ j, E j) → ℝ) :
    gameGradientOp u = fun x ↦ -(GameTheory.weightedNegPseudogradient (fun _ ↦ 1) u x) := by rfl

/-- Coordinatewise evaluation of `gameGradientOp`:
`(gameGradientOp u x) i = gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i)`. -/
@[simp, grind =]
theorem gameGradientOp_apply {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (u : ι → (∀ j, E j) → ℝ) (x : PiLp 2 E) (i : ι) :
    gameGradientOp u x i =
      gradient (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i) := by
  rw [gameGradientOp_def]
  change -(GameTheory.weightedNegPseudogradient (fun _ ↦ 1) u x i) = _
  rw [GameTheory.weightedNegPseudogradient_apply, neg_smul, one_smul, neg_neg]

/-- Simultaneous noisy gradient play iteration
`\boldx_{k+1} = \boldx_k + β_k • (H(\boldx_k) + η_k)`. -/
noncomputable def gradientPlayIter {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (u : ι → (∀ j, E j) → ℝ) (β K₀ : ℝ) (η : ℕ → PiLp 2 E) (x₀ : PiLp 2 E) : ℕ → PiLp 2 E
  | 0 => x₀
  | k + 1 =>
    let x := gradientPlayIter u β K₀ η x₀ k
    x + saStepSize β K₀ k • (gameGradientOp u x + η k)

/-- Definitional equality for `gradientPlayIter`. -/
theorem gradientPlayIter_def {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (u : ι → (∀ j, E j) → ℝ) (β K₀ : ℝ) (η : ℕ → PiLp 2 E) (x₀ : PiLp 2 E) (k : ℕ) :
    gradientPlayIter u β K₀ η x₀ k = match k with
      | 0 => x₀
      | m + 1 =>
        let x := gradientPlayIter u β K₀ η x₀ m
        x + saStepSize β K₀ m • (gameGradientOp u x + η m) := by
  cases k <;> rfl

/-- Initial iterate `gradientPlayIter u β K₀ η x₀ 0 = x₀`. -/
@[simp, grind =]
theorem gradientPlayIter_zero {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (u : ι → (∀ j, E j) → ℝ) (β K₀ : ℝ) (η : ℕ → PiLp 2 E) (x₀ : PiLp 2 E) :
    gradientPlayIter u β K₀ η x₀ 0 = x₀ := by rfl

/-- One-step recurrence for `gradientPlayIter`. -/
@[simp, grind =]
theorem gradientPlayIter_succ {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (u : ι → (∀ j, E j) → ℝ) (β K₀ : ℝ) (η : ℕ → PiLp 2 E) (x₀ : PiLp 2 E) (k : ℕ) :
    gradientPlayIter u β K₀ η x₀ (k + 1) =
      gradientPlayIter u β K₀ η x₀ k +
        saStepSize β K₀ k • (gameGradientOp u (gradientPlayIter u β K₀ η x₀ k) + η k) := by rfl

/-- Exact reduction of gradient play to stochastic approximation:
`gradientPlayIter u β K₀ η x₀ k =`
`saIter (weightedNegPseudogradient (fun _ ↦ 1) u) β K₀ (-η) x₀ k`. -/
theorem gradientPlayIter_eq_saIter {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (u : ι → (∀ j, E j) → ℝ) (β K₀ : ℝ) (η : ℕ → PiLp 2 E) (x₀ : PiLp 2 E) (k : ℕ) :
    gradientPlayIter u β K₀ η x₀ k =
      saIter (GameTheory.weightedNegPseudogradient (fun _ ↦ 1) u) β K₀ (fun j ↦ -η j) x₀ k := by
  induction k with
  | zero => rw [gradientPlayIter_zero, saIter_zero]
  | succ k ih =>
    rw [gradientPlayIter_succ, saIter_succ, ih, gameGradientOp_def]
    have hstep :
        -(GameTheory.weightedNegPseudogradient (fun _ ↦ 1) u
            (saIter (GameTheory.weightedNegPseudogradient (fun _ ↦ 1) u)
              β K₀ (fun j ↦ -η j) x₀ k)) + η k =
          -(GameTheory.weightedNegPseudogradient (fun _ ↦ 1) u
            (saIter (GameTheory.weightedNegPseudogradient (fun _ ↦ 1) u)
              β K₀ (fun j ↦ -η j) x₀ k) + (-η k)) := by
      abel
    rw [hstep, smul_neg, sub_eq_add_neg]

private lemma piLpStrategySet_univ_eq_univ {ι : Type*} {E : ι → Type*} :
    GameTheory.piLpStrategySet (fun i : ι ↦ (Set.univ : Set (E i))) = Set.univ := by
  ext x; simp [GameTheory.mem_piLpStrategySet_iff]

private lemma isVariationalInequalitySol_univ_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : E → E) (x : E) :
    GameTheory.IsVariationalInequalitySol Set.univ G x ↔ G x = 0 := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun ⟨_, hvi⟩ ↦ ?_, fun hzero ↦ ⟨Set.mem_univ x, fun _ _ ↦ by simp [hzero]⟩⟩
  have h := hvi (x - G x) (Set.mem_univ _)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

/-- A `μ`-diagonally strongly concave game with `L`-Lipschitz gradient operator `gameGradientOp u`
induces `IsStronglyMonotoneLipschitz (weightedNegPseudogradient (fun _ ↦ 1) u) μ L`. -/
theorem isStronglyMonotoneLipschitz_weightedNegPseudogradient {ι : Type*} {E : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {u : ι → (∀ j, E j) → ℝ} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hdsc : GameTheory.IsDiagonallyStronglyConcaveOn (fun _ ↦ Set.univ) (fun _ ↦ 1) μ u)
    (hlip : ∀ x y : PiLp 2 E, ‖gameGradientOp u x - gameGradientOp u y‖ ≤ L * ‖x - y‖) :
    IsStronglyMonotoneLipschitz (GameTheory.weightedNegPseudogradient (fun _ ↦ 1) u) μ L := by
  rw [GameTheory.isDiagonallyStronglyConcaveOn_iff, piLpStrategySet_univ_eq_univ] at hdsc
  rw [isStronglyMonotoneLipschitz_iff]
  refine ⟨hμ, hL, fun x y ↦ hdsc x trivial y trivial, fun x y ↦ ?_⟩
  have heq : ‖GameTheory.weightedNegPseudogradient (fun _ ↦ 1) u x -
      GameTheory.weightedNegPseudogradient (fun _ ↦ 1) u y‖ =
      ‖gameGradientOp u x - gameGradientOp u y‖ := by
    rw [gameGradientOp_def, neg_sub_neg, norm_sub_rev]
  exact heq ▸ hlip x y

/-- For a smooth concave game on `Set.univ`, `x` is a pure Nash equilibrium if and only if
`weightedNegPseudogradient (fun _ ↦ 1) u x = 0`. -/
theorem isNashEquilibrium_iff_weightedNegPseudogradient_eq_zero {ι : Type*} {E : ι → Type*}
    [Finite ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {u : ι → (∀ j, E j) → ℝ}
    (hconc : ∀ i (x : ∀ j, E j), ConcaveOn ℝ Set.univ (fun y ↦ u i (Function.update x i y)))
    (hdiff : ∀ i (x : ∀ j, E j),
      DifferentiableAt ℝ (fun y ↦ u i (Function.update x i y)) (x i))
    (x : PiLp 2 E) :
    GameTheory.IsNashEquilibrium u (WithLp.ofLp x) ↔
      GameTheory.weightedNegPseudogradient (fun _ ↦ 1) u x = 0 := by
  let _ := Fintype.ofFinite ι
  rw [← GameTheory.isNashEquilibriumOn_univ_iff,
    GameTheory.isNashEquilibriumOn_iff_isVariationalInequalitySol_pseudogradient
      (r := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) (fun i x _ ↦ hconc i x)
      (fun i x _ ↦ hdiff i x),
    piLpStrategySet_univ_eq_univ, isVariationalInequalitySol_univ_iff]

/-- Unique existence of a pure Nash equilibrium for an unconstrained `μ`-diagonally strongly
concave smooth game with `L`-Lipschitz gradient operator on a nontrivial `PiLp 2 E`. -/
theorem existsUnique_isNashEquilibrium_of_isDiagonallyStronglyConcaveOn {ι : Type*}
    {E : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] [Nontrivial (PiLp 2 E)]
    {u : ι → (∀ j, E j) → ℝ} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hconc : ∀ i (x : ∀ j, E j), ConcaveOn ℝ Set.univ (fun y ↦ u i (Function.update x i y)))
    (hdiff : ∀ i (x : ∀ j, E j),
      DifferentiableAt ℝ (fun y ↦ u i (Function.update x i y)) (x i))
    (hdsc : GameTheory.IsDiagonallyStronglyConcaveOn (fun _ ↦ Set.univ) (fun _ ↦ 1) μ u)
    (hlip : ∀ x y : PiLp 2 E, ‖gameGradientOp u x - gameGradientOp u y‖ ≤ L * ‖x - y‖) :
    ∃! xStar : PiLp 2 E, GameTheory.IsNashEquilibrium u (WithLp.ofLp xStar) := by
  obtain ⟨xStar, hroot, huniq⟩ := existsUnique_zero_of_isStronglyMonotoneLipschitz
    (isStronglyMonotoneLipschitz_weightedNegPseudogradient hμ hL hdsc hlip)
  have hiff := isNashEquilibrium_iff_weightedNegPseudogradient_eq_zero hconc hdiff
  exact ⟨xStar, (hiff xStar).mpr hroot, fun y hy ↦ huniq y ((hiff y).mp hy)⟩

private lemma gradientPlay_sa_data {Ω ι : Type*} {E : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {u : ι → (∀ j, E j) → ℝ} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hconc : ∀ i (x : ∀ j, E j), ConcaveOn ℝ Set.univ (fun y ↦ u i (Function.update x i y)))
    (hdiff : ∀ i (x : ∀ j, E j),
      DifferentiableAt ℝ (fun y ↦ u i (Function.update x i y)) (x i))
    (hdsc : GameTheory.IsDiagonallyStronglyConcaveOn (fun _ ↦ Set.univ) (fun _ ↦ 1) μ u)
    (hlip : ∀ x y : PiLp 2 E, ‖gameGradientOp u x - gameGradientOp u y‖ ≤ L * ‖x - y‖)
    (η : ℕ → Ω → PiLp 2 E) (β K₀ : ℝ) (x₀ xStar : PiLp 2 E)
    (hne : GameTheory.IsNashEquilibrium u (WithLp.ofLp xStar)) (k : ℕ) :
    IsStronglyMonotoneLipschitz (GameTheory.weightedNegPseudogradient (fun _ ↦ 1) u) μ L ∧
      GameTheory.weightedNegPseudogradient (fun _ ↦ 1) u xStar = 0 ∧
      ∀ ω, gradientPlayIter u β K₀ (fun j ↦ η j ω) x₀ k =
        saIter (GameTheory.weightedNegPseudogradient (fun _ ↦ 1) u)
          β K₀ (fun j ↦ -η j ω) x₀ k :=
  ⟨isStronglyMonotoneLipschitz_weightedNegPseudogradient hμ hL hdsc hlip,
    (isNashEquilibrium_iff_weightedNegPseudogradient_eq_zero hconc hdiff xStar).mp hne,
    fun ω ↦ gradientPlayIter_eq_saIter u β K₀ (fun j ↦ η j ω) x₀ k⟩

/-- Gradient play mean-square error bound under bounded second-moment martingale-difference noise
(Theorem 1 applied to Section 5.2). -/
theorem gradientPlay_standard_mse_bound {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {E : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ι → (∀ j, E j) → ℝ} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hconc : ∀ i (x : ∀ j, E j), ConcaveOn ℝ Set.univ (fun y ↦ u i (Function.update x i y)))
    (hdiff : ∀ i (x : ∀ j, E j),
      DifferentiableAt ℝ (fun y ↦ u i (Function.update x i y)) (x i))
    (hdsc : GameTheory.IsDiagonallyStronglyConcaveOn (fun _ ↦ Set.univ) (fun _ ↦ 1) μ u)
    (hlip : ∀ x y : PiLp 2 E, ‖gameGradientOp u x - gameGradientOp u y‖ ≤ L * ‖x - y‖)
    {η : ℕ → Ω → PiLp 2 E} {σ : ℝ} (hη : IsBoundedSecondMomentMDS η ℱ P σ)
    {x₀ xStar : PiLp 2 E} (hne : GameTheory.IsNashEquilibrium u (WithLp.ofLp xStar))
    {β K₀ : ℝ} (hβ : constC1 μ ≤ β) (hK₀ : constC2 β μ L ≤ K₀) (k : ℕ) :
    ∫ ω, ‖gradientPlayIter u β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ 2 ∂P ≤
      constC3 x₀ xStar β K₀ μ σ / ((k : ℝ) + K₀) := by
  obtain ⟨hF, hroot, heq⟩ :=
    gradientPlay_sa_data hμ hL hconc hdiff hdsc hlip η β K₀ x₀ xStar hne k
  simp_rw [heq]
  exact sa_standard_mse_bound hF hη.neg hroot hβ hK₀ k

/-- Gradient play `L^p` error bound under heavy-tailed noise (Theorem 2 applied to Section 5.2).
-/
theorem gradientPlay_heavy_rpow_bound {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {E : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] [Nontrivial (PiLp 2 E)]
    [∀ i, MeasurableSpace (E i)] [BorelSpace (PiLp 2 E)] {P : Measure Ω}
    {u : ι → (∀ j, E j) → ℝ} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hconc : ∀ i (x : ∀ j, E j), ConcaveOn ℝ Set.univ (fun y ↦ u i (Function.update x i y)))
    (hdiff : ∀ i (x : ∀ j, E j),
      DifferentiableAt ℝ (fun y ↦ u i (Function.update x i y)) (x i))
    (hdsc : GameTheory.IsDiagonallyStronglyConcaveOn (fun _ ↦ Set.univ) (fun _ ↦ 1) μ u)
    (hlip : ∀ x y : PiLp 2 E, ‖gameGradientOp u x - gameGradientOp u y‖ ≤ L * ‖x - y‖)
    {η : ℕ → Ω → PiLp 2 E} {p σ : ℝ} (hη : IsHeavyTailedNoise η P p σ)
    {β K₀ : ℝ} (hβ : constC4 p μ L ≤ β) (hK₀ : constC5 β μ L ≤ K₀)
    (x₀ : PiLp 2 E) {xStar : PiLp 2 E}
    (hne : GameTheory.IsNashEquilibrium u (WithLp.ofLp xStar)) (k : ℕ) :
    ∫ ω, ‖gradientPlayIter u β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ p ∂P ≤
      constC6 x₀ xStar p β K₀ μ L σ / ((k : ℝ) + K₀) ^ (p - 1) := by
  obtain ⟨hF, hroot, heq⟩ :=
    gradientPlay_sa_data hμ hL hconc hdiff hdsc hlip η β K₀ x₀ xStar hne k
  simp_rw [heq]
  exact sa_heavy_rpow_bound hF hη.neg hβ hK₀ x₀ hroot k

/-- Gradient play `L^1` error bound under heavy-tailed noise (Jensen corollary of Theorem 2
applied to Section 5.2). -/
theorem gradientPlay_heavy_mean_norm_bound {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {E : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] [Nontrivial (PiLp 2 E)]
    [∀ i, MeasurableSpace (E i)] [BorelSpace (PiLp 2 E)] {P : Measure Ω}
    {u : ι → (∀ j, E j) → ℝ} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hconc : ∀ i (x : ∀ j, E j), ConcaveOn ℝ Set.univ (fun y ↦ u i (Function.update x i y)))
    (hdiff : ∀ i (x : ∀ j, E j),
      DifferentiableAt ℝ (fun y ↦ u i (Function.update x i y)) (x i))
    (hdsc : GameTheory.IsDiagonallyStronglyConcaveOn (fun _ ↦ Set.univ) (fun _ ↦ 1) μ u)
    (hlip : ∀ x y : PiLp 2 E, ‖gameGradientOp u x - gameGradientOp u y‖ ≤ L * ‖x - y‖)
    {η : ℕ → Ω → PiLp 2 E} {p σ : ℝ} (hη : IsHeavyTailedNoise η P p σ)
    {β K₀ : ℝ} (hβ : constC4 p μ L ≤ β) (hK₀ : constC5 β μ L ≤ K₀)
    (x₀ : PiLp 2 E) {xStar : PiLp 2 E}
    (hne : GameTheory.IsNashEquilibrium u (WithLp.ofLp xStar)) (k : ℕ) :
    ∫ ω, ‖gradientPlayIter u β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ∂P ≤
      (constC6 x₀ xStar p β K₀ μ L σ) ^ (1 / p) / ((k : ℝ) + K₀) ^ ((p - 1) / p) := by
  obtain ⟨hF, hroot, heq⟩ :=
    gradientPlay_sa_data hμ hL hconc hdiff hdsc hlip η β K₀ x₀ xStar hne k
  simp_rw [heq]
  exact sa_heavy_mean_norm_bound hF hη.neg hβ hK₀ x₀ hroot k

/-- Gradient play mean-square error bound under long-range dependent noise (Theorem 3 applied to
Section 5.2). -/
theorem gradientPlay_lrd_mse_bound {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {E : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] [Nontrivial (PiLp 2 E)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ι → (∀ j, E j) → ℝ} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hconc : ∀ i (x : ∀ j, E j), ConcaveOn ℝ Set.univ (fun y ↦ u i (Function.update x i y)))
    (hdiff : ∀ i (x : ∀ j, E j),
      DifferentiableAt ℝ (fun y ↦ u i (Function.update x i y)) (x i))
    (hdsc : GameTheory.IsDiagonallyStronglyConcaveOn (fun _ ↦ Set.univ) (fun _ ↦ 1) μ u)
    (hlip : ∀ x y : PiLp 2 E, ‖gameGradientOp u x - gameGradientOp u y‖ ≤ L * ‖x - y‖)
    {η : ℕ → Ω → PiLp 2 E} {σ δ : ℝ} (hη : IsLRDNoise η P σ δ)
    {β K₀ : ℝ} (hβ : constC7 δ μ L ≤ β) (hK₀ : constC8 β μ L ≤ K₀)
    (x₀ : PiLp 2 E) {xStar : PiLp 2 E}
    (hne : GameTheory.IsNashEquilibrium u (WithLp.ofLp xStar)) (k : ℕ) :
    ∫ ω, ‖gradientPlayIter u β K₀ (fun j ↦ η j ω) x₀ k - xStar‖ ^ 2 ∂P ≤
      constC9 x₀ xStar δ β K₀ μ L σ / ((k : ℝ) + K₀) ^ δ := by
  obtain ⟨hF, hroot, heq⟩ :=
    gradientPlay_sa_data hμ hL hconc hdiff hdsc hlip η β K₀ x₀ xStar hne k
  simp_rw [heq]
  exact sa_lrd_mse_bound hF hη.neg hβ hK₀ x₀ hroot k

end GradientPlayApplication

end Papers.arxiv_2603_19648
