module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Masahiro Yamamoto,
   "Uniqueness for an inverse problem of determining order and temporal factor of the source for
   time-fractional evolution equations", arXiv:2606.31113v1, https://arxiv.org/abs/2606.31113v1,
   DOI: https://doi.org/10.1088/1361-6420/aec043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.DirichletSemigroup.Basic
public import Papers.arxiv_2606_31113.ForwardProblem
public import TauCeti.Analysis.PDE.Spectrum.Interval

import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

/-!
# Nonzero-Initial-Data Counterexample to Source Uniqueness (`arxiv-2606.31113`)

Formalizes the concrete nonzero-initial-data time-fractional PDE counterexample from Section 1 of
`main.tex` (`arXiv:2606.31113`, lines 326--407) on the genuine
$L^2(0, 1)$ Dirichlet Laplacian operator
`-TauCeti.PDE.dirichletLaplacianL2 (TauCeti.PDE.intervalDomain 0 1)`:
$$D_t^\alpha (u - a) = -A u + p(t) f \quad \text{in } L^2(0, 1) \times (0, T), \quad
  u - a \in H_\alpha(0, T; L^2(0, 1)),$$
with $a(x) = g(x) = x(1 - x) \neq 0$, $\psi(x) = 1 - 5 x(1 - x)$,
$f(x) = g(x) - g''(x) = x(1 - x) + 2$, $p(t) = E_\alpha(t^\alpha) \neq 0$, and
$u(x, t) = E_\alpha(t^\alpha) g(x)$, witnessing $\langle u(t), \psi \rangle_{L^2(0, 1)} = 0$ for
all $t$ despite $\langle f, \psi \rangle_{L^2(0, 1)} = 1 / 3 \neq 0$ and $p(t) \ge 1$ on
$[0, \infty)$.

## Main declarations

- `Papers.«arxiv-2606.31113».negDirichletLaplacianL2`,
  `Papers.«arxiv-2606.31113».negDirichletLaplacianL2_def`,
  `Papers.«arxiv-2606.31113».negDirichletLaplacianL2_domain`,
  `Papers.«arxiv-2606.31113».negDirichletLaplacianL2_apply`,
  `Papers.«arxiv-2606.31113».isSelfAdjoint_negDirichletLaplacianL2`,
  `Papers.«arxiv-2606.31113».isNonnegative_negDirichletLaplacianL2`,
  `Papers.«arxiv-2606.31113».hasCompactInverse_negDirichletLaplacianL2_of_isBounded`,
  `Papers.«arxiv-2606.31113».isPositiveDefinite_negDirichletLaplacianL2_of_isBounded`,
  `Papers.«arxiv-2606.31113».hasCompactInverse_negDirichletLaplacianL2`,
  `Papers.«arxiv-2606.31113».isPositiveDefinite_negDirichletLaplacianL2`: the positive-definite
  self-adjoint Dirichlet Laplacian $-\Delta_{D,2}$ with compact inverse on bounded open domains and
  on $(a, b)$.
- `Papers.«arxiv-2606.31113».exampleInitialFun`, `Papers.«arxiv-2606.31113».exampleWeightFun`,
  `Papers.«arxiv-2606.31113».exampleSourceFun`, `Papers.«arxiv-2606.31113».exampleInitialLp`,
  `Papers.«arxiv-2606.31113».exampleWeightLp`, `Papers.«arxiv-2606.31113».exampleSourceLp`,
  `Papers.«arxiv-2606.31113».exampleInitialLp_mem_domain`,
  `Papers.«arxiv-2606.31113».negDirichletLaplacianL2_exampleInitialLp`,
  `Papers.«arxiv-2606.31113».inner_exampleInitialLp_self`,
  `Papers.«arxiv-2606.31113».exampleInitialLp_ne_zero`,
  `Papers.«arxiv-2606.31113».inner_exampleInitialLp_exampleWeightLp`,
  `Papers.«arxiv-2606.31113».inner_exampleSourceLp_exampleWeightLp`,
  `Papers.«arxiv-2606.31113».inner_exampleSourceLp_exampleWeightLp_ne_zero`: the explicit
  polynomials $g(x) = x(1 - x)$, $\psi(x) = 1 - 5 x(1 - x)$, and $f(x) = x(1 - x) + 2$ in
  $L^2(0, 1)$, domain membership and action of $-\Delta_{D,2}$, and exact $L^2(0, 1)$ inner
  products.
- `Papers.«arxiv-2606.31113».IsShiftedFractionalEvolutionSol`,
  `Papers.«arxiv-2606.31113».isShiftedFractionalEvolutionSol_def`,
  `Papers.«arxiv-2606.31113».isShiftedFractionalEvolutionSol_iff`,
  `Papers.«arxiv-2606.31113».isShiftedFractionalEvolutionSol_iff_of_normedSpace`,
  `Papers.«arxiv-2606.31113».isShiftedFractionalEvolutionSol_zero_iff`,
  `Papers.«arxiv-2606.31113».riemannLiouvilleIntegral_mittagLefflerOne_rpow`,
  `Papers.«arxiv-2606.31113».isShiftedFractionalEvolutionSol_example`,
  `Papers.«arxiv-2606.31113».nonzero_initial_nonuniqueness_example`: nonzero-initial Cauchy problem
  predicate, reduction to `IsFractionalEvolutionSol` at $a = 0$, fractional eigenfunction identity
  $I_{0^+}^\alpha[E_\alpha(t^\alpha)](t) = E_\alpha(t^\alpha) - 1$, and the complete Section 1
  nonuniqueness witness.

## Source correspondence

- `main.tex` (`arXiv:2606.31113`, Section 1, lines 326--407):
  - Nonzero-initial Cauchy problem (lines 342--345):
    `Papers.«arxiv-2606.31113».IsShiftedFractionalEvolutionSol`,
    `Papers.«arxiv-2606.31113».isShiftedFractionalEvolutionSol_zero_iff`.
  - Concrete $1$D Dirichlet Laplacian operator $A = -\partial_{xx}$ on $L^2(0, 1)$ (lines
    350--355): `Papers.«arxiv-2606.31113».negDirichletLaplacianL2`,
    `Papers.«arxiv-2606.31113».isSelfAdjoint_negDirichletLaplacianL2`,
    `Papers.«arxiv-2606.31113».isNonnegative_negDirichletLaplacianL2`,
    `Papers.«arxiv-2606.31113».hasCompactInverse_negDirichletLaplacianL2`,
    `Papers.«arxiv-2606.31113».isPositiveDefinite_negDirichletLaplacianL2`.
  - Explicit counterexample functions $g, \psi, f$, Mittag-Leffler time factor
    $p(t) = E_\alpha(t^\alpha)$, and orthogonality / nonuniqueness theorem (lines 357--407):
    `Papers.«arxiv-2606.31113».exampleInitialFun`, `Papers.«arxiv-2606.31113».exampleWeightFun`,
    `Papers.«arxiv-2606.31113».exampleSourceFun`, `Papers.«arxiv-2606.31113».exampleInitialLp`,
    `Papers.«arxiv-2606.31113».exampleWeightLp`, `Papers.«arxiv-2606.31113».exampleSourceLp`,
    `Papers.«arxiv-2606.31113».exampleInitialLp_mem_domain`,
    `Papers.«arxiv-2606.31113».negDirichletLaplacianL2_exampleInitialLp`,
    `Papers.«arxiv-2606.31113».exampleInitialLp_ne_zero`,
    `Papers.«arxiv-2606.31113».inner_exampleInitialLp_exampleWeightLp`,
    `Papers.«arxiv-2606.31113».inner_exampleSourceLp_exampleWeightLp`,
    `Papers.«arxiv-2606.31113».riemannLiouvilleIntegral_mittagLefflerOne_rpow`,
    `Papers.«arxiv-2606.31113».isShiftedFractionalEvolutionSol_example`,
    `Papers.«arxiv-2606.31113».nonzero_initial_nonuniqueness_example`.

-/

@[expose] public section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace LinearPMap Real Topology

namespace Papers.arxiv_2606_31113

/-! ### 1. Positive-Definite Self-Adjoint Dirichlet Laplacian with Compact Inverse -/

section NegDirichletLaplacian

/-- The positive Dirichlet Laplacian operator $-\Delta_{D,2}$ on $L^2(\Omega)$ for an open subset
$\Omega$ of a finite-dimensional real inner product space $E$, defined as the negation of
`TauCeti.PDE.dirichletLaplacianL2 Ω`. -/
noncomputable def negDirichletLaplacianL2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens E) :
    Lp ℝ 2 (volume.restrict (Ω : Set E)) →ₗ.[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set E)) :=
  -TauCeti.PDE.dirichletLaplacianL2 Ω

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».negDirichletLaplacianL2`. -/
lemma negDirichletLaplacianL2_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (Ω : Opens E) :
    negDirichletLaplacianL2 Ω = -TauCeti.PDE.dirichletLaplacianL2 Ω :=
  rfl

@[simp, grind =]
theorem negDirichletLaplacianL2_domain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (Ω : Opens E) :
    (negDirichletLaplacianL2 Ω).domain = (TauCeti.PDE.dirichletLaplacianL2 Ω).domain :=
  rfl

@[simp, grind =]
theorem negDirichletLaplacianL2_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (Ω : Opens E)
    (u : (negDirichletLaplacianL2 Ω).domain) :
    negDirichletLaplacianL2 Ω u =
      -TauCeti.PDE.dirichletLaplacianL2 Ω ⟨(u : Lp ℝ 2 _), u.2⟩ :=
  rfl

/-- Self-adjointness of `negDirichletLaplacianL2 Ω` on $L^2(\Omega)$. -/
theorem isSelfAdjoint_negDirichletLaplacianL2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens E) :
    IsSelfAdjoint (negDirichletLaplacianL2 Ω) := by
  have hsa := TauCeti.PDE.isSelfAdjoint_dirichletLaplacianL2 Ω
  have hneg : -TauCeti.PDE.dirichletLaplacianL2 Ω =
      (-1 : ℝ) • TauCeti.PDE.dirichletLaplacianL2 Ω :=
    LinearPMap.ext rfl fun _ _ _ ↦ (_root_.neg_one_smul ℝ _).symm
  rw [negDirichletLaplacianL2_def, hneg, LinearPMap.isSelfAdjoint_def,
    LinearPMap.adjoint_smul _ (by norm_num : (-1 : ℝ) ≠ 0),
    starRingEnd_apply, star_neg, star_one, LinearPMap.isSelfAdjoint_def.mp hsa]

/-- Nonnegativity of `negDirichletLaplacianL2 Ω`: $\langle u, -\Delta_{D,2} u \rangle_{L^2(\Omega)}
\ge 0$ for every $u \in \mathcal{D}(-\Delta_{D,2})$. -/
theorem isNonnegative_negDirichletLaplacianL2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Ω : Opens E) :
    (negDirichletLaplacianL2 Ω).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff_real]
  rintro ⟨u, hu_mem⟩
  obtain ⟨uW, huW, hu⟩ :=
    TauCeti.PDE.exists_w1p0_of_mem_dirichletLaplacianL2_domain Ω ⟨u, hu_mem⟩
  have hdiag := hu uW
  rw [real_inner_self_eq_norm_sq, huW, real_inner_comm] at hdiag
  rw [negDirichletLaplacianL2_apply, inner_neg_right]
  dsimp only
  rw [← hdiag]
  exact sq_nonneg _

private lemma hasCompactResolvent_negDirichletLaplacianL2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} (hΩ : IsBounded (Ω : Set E)) :
    (negDirichletLaplacianL2 Ω).HasCompactResolvent := by
  let _ : NormedAddCommGroup (TauCeti.W1p0 volume Ω 2) := TauCeti.W1p0.instNormedAddCommGroup
  rw [negDirichletLaplacianL2_def, LinearPMap.hasCompactResolvent_neg_iff]
  have hmem : (1 : ℝ) ∈ (TauCeti.PDE.dirichletLaplacianL2 Ω).resolventSet :=
    (TauCeti.PDE.isMDissipative_dirichletLaplacianL2 Ω).mem_resolventSet one_pos
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent hmem ?_
  rw [TauCeti.PDE.resolvent_eq_dirichletResolventL2 Ω one_pos,
    TauCeti.PDE.dirichletResolventL2_def]
  exact (TauCeti.W1p0.isCompactOperator_valueL (mu := volume) (Omega := Ω) (p := 2)
    ENNReal.ofNat_ne_top hΩ).comp_clm (TauCeti.PDE.dirichletResolventW1p0 Ω one_pos)

private lemma zero_mem_resolventSet_negDirichletLaplacianL2_of_poincare
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {C : ℝ} (hC : 0 < C)
    (hpoinc : ∀ u : TauCeti.W1p0 volume Ω 2,
      ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ≤
        C * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖) :
    (0 : ℝ) ∈ (negDirichletLaplacianL2 Ω).resolventSet := by
  refine (isSelfAdjoint_negDirichletLaplacianL2 Ω).mem_resolventSet_of_norm_le
    (c := (C ^ 2)⁻¹) (inv_pos.mpr (sq_pos_of_pos hC)) ?_
  intro x
  let u : Lp ℝ 2 (volume.restrict (Ω : Set E)) := x.1
  obtain ⟨uW, huW, hu⟩ :=
    TauCeti.PDE.exists_w1p0_of_mem_dirichletLaplacianL2_domain Ω ⟨u, x.2⟩
  have hdiag := hu uW
  dsimp only at huW hdiag
  rw [real_inner_self_eq_norm_sq, huW, real_inner_comm] at hdiag
  have hpoinc_u : ‖u‖ ≤ C * ‖TauCeti.W1p.gradient (uW : TauCeti.W1p volume Ω 2)‖ := by
    rw [← huW]
    exact hpoinc uW
  have hpoinc_sq : ‖u‖ ^ 2 ≤ C ^ 2 * ‖TauCeti.W1p.gradient (uW : TauCeti.W1p volume Ω 2)‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hpoinc_u 2).trans_eq (mul_pow _ _ 2)
  have hshift_norm : ‖(0 : ℝ) • u - negDirichletLaplacianL2 Ω x‖ =
      ‖TauCeti.PDE.dirichletLaplacianL2 Ω ⟨u, x.2⟩‖ := by
    have hvec : (0 : ℝ) • u - negDirichletLaplacianL2 Ω x =
        TauCeti.PDE.dirichletLaplacianL2 Ω ⟨u, x.2⟩ := by
      rw [_root_.zero_smul, zero_sub, negDirichletLaplacianL2_apply, neg_neg]
    exact congrArg norm hvec
  have hcs : ‖TauCeti.W1p.gradient (uW : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
      ‖u‖ * ‖(0 : ℝ) • u - negDirichletLaplacianL2 Ω x‖ := by
    rw [hdiag, hshift_norm]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm u _)
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
  · change (C ^ 2)⁻¹ * ‖u‖ ≤ ‖(0 : ℝ) • u - negDirichletLaplacianL2 Ω x‖
    rw [← hu0, mul_zero]
    exact norm_nonneg _
  · change (C ^ 2)⁻¹ * ‖u‖ ≤ ‖(0 : ℝ) • u - negDirichletLaplacianL2 Ω x‖
    rw [inv_mul_le_iff₀ (sq_pos_of_pos hC)]
    have hmul : ‖u‖ * ‖u‖ ≤ C ^ 2 * (‖u‖ * ‖(0 : ℝ) • u - negDirichletLaplacianL2 Ω x‖) := by
      calc ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (sq ‖u‖).symm
        _ ≤ C ^ 2 * ‖TauCeti.W1p.gradient (uW : TauCeti.W1p volume Ω 2)‖ ^ 2 := hpoinc_sq
        _ ≤ C ^ 2 * (‖u‖ * ‖(0 : ℝ) • u - negDirichletLaplacianL2 Ω x‖) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg C)
    nlinarith

/-- On any bounded open domain $\Omega \subseteq \mathbb{R}^{n+1}$, `negDirichletLaplacianL2 Ω` has
compact inverse. -/
theorem hasCompactInverse_negDirichletLaplacianL2_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (negDirichletLaplacianL2 Ω).HasCompactInverse := by
  rw [LinearPMap.hasCompactInverse_iff]
  refine ⟨?_, hasCompactResolvent_negDirichletLaplacianL2 hΩ⟩
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))).mp hΩ
  let R : ℝ := max r 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right r 1)
  have hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R :=
    hr.trans (Metric.ball_subset_ball (le_max_left r 1))
  exact zero_mem_resolventSet_negDirichletLaplacianL2_of_poincare (C := 2 * R) (by positivity)
    fun u ↦ TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball u.2

/-- On any bounded open domain $\Omega \subseteq \mathbb{R}^{n+1}$, `negDirichletLaplacianL2 Ω` is
positive-definite. -/
theorem isPositiveDefinite_negDirichletLaplacianL2_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (negDirichletLaplacianL2 Ω).IsPositiveDefinite :=
  LinearPMap.isPositiveDefinite_of_isNonnegative_hasCompactInverse
    (isSelfAdjoint_negDirichletLaplacianL2 Ω)
    (isNonnegative_negDirichletLaplacianL2 Ω)
    (hasCompactInverse_negDirichletLaplacianL2_of_isBounded hΩ)

/-- On the open interval $(a, b) \subset \mathbb{R}^1$,
`negDirichletLaplacianL2 (intervalDomain a b)` has compact inverse. -/
theorem hasCompactInverse_negDirichletLaplacianL2 (a b : ℝ) :
    (negDirichletLaplacianL2 (TauCeti.PDE.intervalDomain a b)).HasCompactInverse :=
  hasCompactInverse_negDirichletLaplacianL2_of_isBounded (n := 0)
    TauCeti.PDE.isBounded_intervalDomain

/-- On the open interval $(a, b) \subset \mathbb{R}^1$,
`negDirichletLaplacianL2 (intervalDomain a b)` is positive-definite. -/
theorem isPositiveDefinite_negDirichletLaplacianL2 (a b : ℝ) :
    (negDirichletLaplacianL2 (TauCeti.PDE.intervalDomain a b)).IsPositiveDefinite :=
  isPositiveDefinite_negDirichletLaplacianL2_of_isBounded (n := 0)
    TauCeti.PDE.isBounded_intervalDomain

end NegDirichletLaplacian

/-! ### 2. Concrete Functions on $(0, 1)$ and Dirichlet Laplacian Action -/

section ConcreteIntervalFunctions

private noncomputable def lineEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private lemma lineEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 1)) : lineEquiv.symm x = x 0 := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i
  exact (OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) (x 0) 0).symm

private lemma lineEquiv_apply_zero (t : ℝ) : lineEquiv t 0 = t := by
  rw [← lineEquiv_symm_apply, LinearIsometryEquiv.symm_apply_apply]

private lemma measurePreserving_lineEquiv : MeasurePreserving lineEquiv volume volume :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr

private lemma preimage_lineEquiv_intervalDomain (a b : ℝ) :
    lineEquiv ⁻¹' (TauCeti.PDE.intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) = Ioo a b := by
  ext t
  simp [TauCeti.PDE.mem_intervalDomain, lineEquiv_apply_zero]

private lemma frontier_intervalDomain_zero_one_subset :
    frontier (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      {x | x 0 = 0 ∨ x 0 = 1} := by
  have heq : (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) =
      lineEquiv.symm ⁻¹' Ioo (0 : ℝ) 1 := by
    ext x
    simp [TauCeti.PDE.mem_intervalDomain, lineEquiv_symm_apply]
  rw [heq]
  refine (lineEquiv.symm.continuous.frontier_preimage_subset _).trans ?_
  intro x hx
  have hmem : lineEquiv.symm x ∈ ({0, 1} : Set ℝ) := (frontier_Ioo zero_lt_one).subset hx
  simpa [lineEquiv_symm_apply] using hmem

/-- The concrete initial/spatial profile $g(x) = x_0(1 - x_0)$ on $\mathbb{R}^1$. -/
noncomputable def exampleInitialFun (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x 0 * (1 - x 0)

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».exampleInitialFun`. -/
lemma exampleInitialFun_def (x : EuclideanSpace ℝ (Fin 1)) :
    exampleInitialFun x = x 0 * (1 - x 0) :=
  rfl

@[simp, grind =]
theorem exampleInitialFun_apply (x : EuclideanSpace ℝ (Fin 1)) :
    exampleInitialFun x = x 0 * (1 - x 0) :=
  rfl

/-- The concrete observation weight $\psi(x) = 1 - 5 x_0(1 - x_0)$ on $\mathbb{R}^1$. -/
noncomputable def exampleWeightFun (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 - 5 * x 0 * (1 - x 0)

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».exampleWeightFun`. -/
lemma exampleWeightFun_def (x : EuclideanSpace ℝ (Fin 1)) :
    exampleWeightFun x = 1 - 5 * x 0 * (1 - x 0) :=
  rfl

@[simp, grind =]
theorem exampleWeightFun_apply (x : EuclideanSpace ℝ (Fin 1)) :
    exampleWeightFun x = 1 - 5 * x 0 * (1 - x 0) :=
  rfl

/-- The concrete spatial source profile $f(x) = g(x) - g''(x) = x_0(1 - x_0) + 2$ on
$\mathbb{R}^1$. -/
noncomputable def exampleSourceFun (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x 0 * (1 - x 0) + 2

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».exampleSourceFun`. -/
lemma exampleSourceFun_def (x : EuclideanSpace ℝ (Fin 1)) :
    exampleSourceFun x = x 0 * (1 - x 0) + 2 :=
  rfl

@[simp, grind =]
theorem exampleSourceFun_apply (x : EuclideanSpace ℝ (Fin 1)) :
    exampleSourceFun x = x 0 * (1 - x 0) + 2 :=
  rfl

private lemma contDiff_coord_zero : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = lineEquiv.symm :=
    funext fun x ↦ (lineEquiv_symm_apply x).symm
  rw [heq]
  exact lineEquiv.symm.contDiff

private lemma contDiff_exampleInitialFun : ContDiff ℝ ⊤ exampleInitialFun :=
  contDiff_coord_zero.mul (contDiff_const.sub contDiff_coord_zero)

private lemma contDiff_exampleWeightFun : ContDiff ℝ ⊤ exampleWeightFun :=
  contDiff_const.sub ((contDiff_const.mul contDiff_coord_zero).mul
    (contDiff_const.sub contDiff_coord_zero))

private lemma contDiff_exampleSourceFun : ContDiff ℝ ⊤ exampleSourceFun :=
  (contDiff_coord_zero.mul (contDiff_const.sub contDiff_coord_zero)).add contDiff_const

private lemma memLp_of_continuous_intervalDomain {φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hφ : Continuous φ) :
    MemLp φ 2
      (volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) := by
  have hbdd : IsBounded (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))) :=
    TauCeti.PDE.isBounded_intervalDomain
  have : IsFiniteMeasure
      (volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict.mpr hbdd.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hφ.continuousOn
  refine MemLp.of_bound hφ.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (TauCeti.PDE.intervalDomain 0 1).isOpen.measurableSet] with x hx
  exact hC x (subset_closure hx)

/-- Square-integrability of `exampleInitialFun` on $(0, 1)$. -/
theorem memLp_exampleInitialFun :
    MemLp exampleInitialFun 2
      (volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) :=
  memLp_of_continuous_intervalDomain contDiff_exampleInitialFun.continuous

/-- Square-integrability of `exampleWeightFun` on $(0, 1)$. -/
theorem memLp_exampleWeightFun :
    MemLp exampleWeightFun 2
      (volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) :=
  memLp_of_continuous_intervalDomain contDiff_exampleWeightFun.continuous

/-- Square-integrability of `exampleSourceFun` on $(0, 1)$. -/
theorem memLp_exampleSourceFun :
    MemLp exampleSourceFun 2
      (volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) :=
  memLp_of_continuous_intervalDomain contDiff_exampleSourceFun.continuous

/-- The $L^2(0, 1)$ class of $g(x) = x(1 - x)$. -/
noncomputable def exampleInitialLp :
    Lp ℝ 2 (volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) :=
  memLp_exampleInitialFun.toLp exampleInitialFun

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».exampleInitialLp`. -/
lemma exampleInitialLp_def :
    exampleInitialLp = memLp_exampleInitialFun.toLp exampleInitialFun :=
  rfl

/-- Almost-everywhere evaluation of `exampleInitialLp` on `(0, 1)`. -/
theorem coeFn_exampleInitialLp :
    (exampleInitialLp : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
      exampleInitialFun := by
  rw [exampleInitialLp_def]
  exact memLp_exampleInitialFun.coeFn_toLp

/-- The $L^2(0, 1)$ class of $\psi(x) = 1 - 5 x(1 - x)$. -/
noncomputable def exampleWeightLp :
    Lp ℝ 2 (volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) :=
  memLp_exampleWeightFun.toLp exampleWeightFun

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».exampleWeightLp`. -/
lemma exampleWeightLp_def :
    exampleWeightLp = memLp_exampleWeightFun.toLp exampleWeightFun :=
  rfl

/-- Almost-everywhere evaluation of `exampleWeightLp` on `(0, 1)`. -/
theorem coeFn_exampleWeightLp :
    (exampleWeightLp : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
      exampleWeightFun := by
  rw [exampleWeightLp_def]
  exact memLp_exampleWeightFun.coeFn_toLp

/-- The $L^2(0, 1)$ class of $f(x) = x(1 - x) + 2$. -/
noncomputable def exampleSourceLp :
    Lp ℝ 2 (volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) :=
  memLp_exampleSourceFun.toLp exampleSourceFun

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».exampleSourceLp`. -/
lemma exampleSourceLp_def :
    exampleSourceLp = memLp_exampleSourceFun.toLp exampleSourceFun :=
  rfl

/-- Almost-everywhere evaluation of `exampleSourceLp` on `(0, 1)`. -/
theorem coeFn_exampleSourceLp :
    (exampleSourceLp : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
      exampleSourceFun := by
  rw [exampleSourceLp_def]
  exact memLp_exampleSourceFun.coeFn_toLp

private lemma laplacian_exampleInitialFun (x : EuclideanSpace ℝ (Fin 1)) :
    Δ exampleInitialFun x = -2 := by
  let q : ℝ → ℝ := fun t ↦ t * (1 - t)
  have hcomp : exampleInitialFun = q ∘ lineEquiv.symm := by
    ext y
    simp [q, lineEquiv_symm_apply]
  have hd1 : ∀ s : ℝ, HasDerivAt q (1 - 2 * s) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u * (1 - u)) (1 * (1 - s) + s * (0 - 1)) s :=
      (hasDerivAt_id s).mul ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
    exact h1.congr_deriv (by ring)
  have hd2 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ 1 - 2 * u) (-2) s := fun s ↦ by
    have h2 : HasDerivAt (fun u : ℝ ↦ 1 - 2 * u) (0 - 2 * 1) s :=
      (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul 2)
    exact h2.congr_deriv (by ring)
  rw [hcomp, TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply,
    laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one,
    funext fun s ↦ (hd1 s).deriv, (hd2 (lineEquiv.symm x)).deriv]

private lemma exampleInitialFun_frontier
    {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ frontier (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) :
    exampleInitialFun x = 0 := by
  rcases frontier_intervalDomain_zero_one_subset hx with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma dirichletResolventL2_exampleSourceLp :
    TauCeti.PDE.dirichletResolventL2 (TauCeti.PDE.intervalDomain 0 1) one_pos exampleSourceLp =
      exampleInitialLp := by
  let Ω := TauCeti.PDE.intervalDomain 0 1
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) :=
    TauCeti.PDE.isBounded_intervalDomain
  have hΔ : MemLp (Δ exampleInitialFun) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
    (memLp_of_continuous_intervalDomain (continuous_const (y := (-2 : ℝ)))).ae_eq
      (Eventually.of_forall fun x ↦ (laplacian_exampleInitialFun x).symm)
  obtain ⟨u, hu_ae, hsol⟩ := TauCeti.PDE.exists_isWeakSolutionDirichlet_laplacian_of_contDiffOn
    (mu := volume) hbdd (contDiff_exampleInitialFun.of_le le_top).contDiffOn
    contDiff_exampleInitialFun.continuous.continuousOn
    (fun x hx ↦ exampleInitialFun_frontier hx) hΔ
  have hu_val : TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) = exampleInitialLp := by
    refine Lp.ext ?_
    exact hu_ae.trans coeFn_exampleInitialLp.symm
  have htwo_eq : hΔ.neg.toLp (-Δ exampleInitialFun) = exampleSourceLp - exampleInitialLp := by
    refine Lp.ext ?_
    filter_upwards [hΔ.neg.coeFn_toLp, Lp.coeFn_sub exampleSourceLp exampleInitialLp,
      coeFn_exampleSourceLp, coeFn_exampleInitialLp] with x h1 h2 h3 h4
    rw [h1, Pi.neg_apply, laplacian_exampleInitialFun, h2, Pi.sub_apply, h3, h4,
      exampleSourceFun_def, exampleInitialFun_def]
    ring
  have hu_res : u = TauCeti.PDE.dirichletResolventW1p0 Ω one_pos exampleSourceLp := by
    refine TauCeti.PDE.eq_dirichletResolventW1p0 Ω one_pos fun v ↦ ?_
    have hv := hsol.energyFormH1_eq_dirichletForcing v
    rw [TauCeti.PDE.dirichletForcing_apply, htwo_eq,
      TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner
        (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2),
      inner_sub_left] at hv
    rw [TauCeti.PDE.dirichletForm_apply, one_mul, hu_val]
    linarith
  rw [TauCeti.PDE.dirichletResolventL2_apply, ← hu_res, hu_val]

/-- The initial profile `exampleInitialLp` belongs to the domain of the $L^2(0, 1)$ Dirichlet
Laplacian `negDirichletLaplacianL2 (intervalDomain 0 1)`. -/
theorem exampleInitialLp_mem_domain :
    exampleInitialLp ∈
      (negDirichletLaplacianL2 (TauCeti.PDE.intervalDomain 0 1)).domain := by
  rw [negDirichletLaplacianL2_domain, TauCeti.PDE.dirichletLaplacianL2_domain_def]
  exact ⟨exampleSourceLp, dirichletResolventL2_exampleSourceLp⟩

/-- Action of `negDirichletLaplacianL2 (intervalDomain 0 1)` on `exampleInitialLp`:
$(-\Delta_{D,2}) g = f - g$ (representing the constant function $2$ on $(0, 1)$). -/
theorem negDirichletLaplacianL2_exampleInitialLp :
    negDirichletLaplacianL2 (TauCeti.PDE.intervalDomain 0 1)
      ⟨exampleInitialLp, exampleInitialLp_mem_domain⟩ =
      exampleSourceLp - exampleInitialLp := by
  rw [negDirichletLaplacianL2_apply,
    TauCeti.PDE.dirichletLaplacianL2_def (TauCeti.PDE.intervalDomain 0 1)
      dirichletResolventL2_exampleSourceLp]
  abel

private lemma setIntegral_intervalDomain_zero_one (h : ℝ → ℝ) :
    (∫ x in (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))), h (x 0)) =
      ∫ t in (0 : ℝ)..1, h t := by
  have h1 : (∫ x in (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))), h (x 0)) =
      ∫ t in lineEquiv ⁻¹' (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
        h (lineEquiv t 0) :=
    (measurePreserving_lineEquiv.setIntegral_preimage_emb
      lineEquiv.toHomeomorph.measurableEmbedding (fun x ↦ h (x 0)) _).symm
  rw [h1, preimage_lineEquiv_intervalDomain, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [lineEquiv_apply_zero]

private lemma inner_lp_intervalDomain_eq {u v :
    Lp ℝ 2 (volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))))}
    {φ ψ : ℝ → ℝ}
    (hu : (u : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ φ (x 0))
    (hv : (v : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ ψ (x 0)) :
    ⟪u, v⟫_ℝ = ∫ t in (0 : ℝ)..1, φ t * ψ t := by
  rw [L2.inner_def]
  have hcongr : (∫ x in (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
      ⟪u x, v x⟫_ℝ) =
      ∫ x in (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))),
        φ (x 0) * ψ (x 0) := by
    refine integral_congr_ae ?_
    filter_upwards [hu, hv] with x hux hvx
    rw [Real.inner_apply, hux, hvx, mul_comm]
  rw [hcongr, setIntegral_intervalDomain_zero_one (fun t ↦ φ t * ψ t)]

private lemma integral_zero_one_pow (k : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ k = 1 / ((k : ℝ) + 1) := by
  rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]

/-- Exact squared $L^2(0, 1)$ norm $\langle g, g \rangle_{L^2(0, 1)} = 1 / 30$. -/
theorem inner_exampleInitialLp_self :
    ⟪exampleInitialLp, exampleInitialLp⟫_ℝ = 1 / 30 := by
  have h_init : (exampleInitialLp : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ x 0 * (1 - x 0) :=
    coeFn_exampleInitialLp
  rw [inner_lp_intervalDomain_eq (φ := fun t ↦ t * (1 - t)) (ψ := fun t ↦ t * (1 - t))
    h_init h_init]
  have hexp : (fun t : ℝ ↦ t * (1 - t) * (t * (1 - t))) =
      fun t : ℝ ↦ t ^ 2 - 2 * t ^ 3 + t ^ 4 := by
    ext t; ring
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  have hint3 : IntervalIntegrable (fun t : ℝ ↦ 2 * t ^ 3) volume 0 1 :=
    ((continuous_pow 3).const_mul 2).intervalIntegrable 0 1
  have hint4 : IntervalIntegrable (fun t : ℝ ↦ t ^ 4) volume 0 1 :=
    (continuous_pow 4).intervalIntegrable 0 1
  rw [hexp, intervalIntegral.integral_add (hint2.sub hint3) hint4,
    intervalIntegral.integral_sub hint2 hint3, intervalIntegral.integral_const_mul,
    integral_zero_one_pow 2, integral_zero_one_pow 3, integral_zero_one_pow 4]
  norm_num

/-- Nonvanishing of the initial datum `exampleInitialLp` in $L^2(0, 1)$. -/
theorem exampleInitialLp_ne_zero : exampleInitialLp ≠ 0 := by
  intro h0
  have hinner := inner_exampleInitialLp_self
  rw [h0, inner_zero_left] at hinner
  norm_num at hinner

/-- Exact orthogonality $\langle g, \psi \rangle_{L^2(0, 1)} = 0$. -/
theorem inner_exampleInitialLp_exampleWeightLp :
    ⟪exampleInitialLp, exampleWeightLp⟫_ℝ = 0 := by
  have h_init : (exampleInitialLp : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ x 0 * (1 - x 0) :=
    coeFn_exampleInitialLp
  have h_wt : (exampleWeightLp : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ 1 - 5 * x 0 * (1 - x 0) :=
    coeFn_exampleWeightLp
  rw [inner_lp_intervalDomain_eq (φ := fun t ↦ t * (1 - t))
    (ψ := fun t ↦ 1 - 5 * t * (1 - t)) h_init h_wt]
  have hexp : (fun t : ℝ ↦ t * (1 - t) * (1 - 5 * t * (1 - t))) =
      fun t : ℝ ↦ t ^ 1 - 6 * t ^ 2 + 10 * t ^ 3 - 5 * t ^ 4 := by
    ext t; ring
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ 1) volume 0 1 :=
    (continuous_pow 1).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ 6 * t ^ 2) volume 0 1 :=
    ((continuous_pow 2).const_mul 6).intervalIntegrable 0 1
  have hint3 : IntervalIntegrable (fun t : ℝ ↦ 10 * t ^ 3) volume 0 1 :=
    ((continuous_pow 3).const_mul 10).intervalIntegrable 0 1
  have hint4 : IntervalIntegrable (fun t : ℝ ↦ 5 * t ^ 4) volume 0 1 :=
    ((continuous_pow 4).const_mul 5).intervalIntegrable 0 1
  rw [hexp, intervalIntegral.integral_sub ((hint1.sub hint2).add hint3) hint4,
    intervalIntegral.integral_add (hint1.sub hint2) hint3,
    intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_zero_one_pow 1, integral_zero_one_pow 2,
    integral_zero_one_pow 3, integral_zero_one_pow 4]
  norm_num

/-- Exact source pairing $\langle f, \psi \rangle_{L^2(0, 1)} = 1 / 3$. -/
theorem inner_exampleSourceLp_exampleWeightLp :
    ⟪exampleSourceLp, exampleWeightLp⟫_ℝ = 1 / 3 := by
  have h_src : (exampleSourceLp : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ x 0 * (1 - x 0) + 2 :=
    coeFn_exampleSourceLp
  have h_wt : (exampleWeightLp : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ 1 - 5 * x 0 * (1 - x 0) :=
    coeFn_exampleWeightLp
  rw [inner_lp_intervalDomain_eq (φ := fun t ↦ t * (1 - t) + 2)
    (ψ := fun t ↦ 1 - 5 * t * (1 - t)) h_src h_wt]
  have hexp : (fun t : ℝ ↦ (t * (1 - t) + 2) * (1 - 5 * t * (1 - t))) =
      fun t : ℝ ↦ 2 * t ^ 0 - 9 * t ^ 1 + 4 * t ^ 2 + 10 * t ^ 3 - 5 * t ^ 4 := by
    ext t; ring
  have hint0 : IntervalIntegrable (fun t : ℝ ↦ 2 * t ^ 0) volume 0 1 :=
    ((continuous_pow 0).const_mul 2).intervalIntegrable 0 1
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ 9 * t ^ 1) volume 0 1 :=
    ((continuous_pow 1).const_mul 9).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ 4 * t ^ 2) volume 0 1 :=
    ((continuous_pow 2).const_mul 4).intervalIntegrable 0 1
  have hint3 : IntervalIntegrable (fun t : ℝ ↦ 10 * t ^ 3) volume 0 1 :=
    ((continuous_pow 3).const_mul 10).intervalIntegrable 0 1
  have hint4 : IntervalIntegrable (fun t : ℝ ↦ 5 * t ^ 4) volume 0 1 :=
    ((continuous_pow 4).const_mul 5).intervalIntegrable 0 1
  rw [hexp,
    intervalIntegral.integral_sub (((hint0.sub hint1).add hint2).add hint3) hint4,
    intervalIntegral.integral_add ((hint0.sub hint1).add hint2) hint3,
    intervalIntegral.integral_add (hint0.sub hint1) hint2,
    intervalIntegral.integral_sub hint0 hint1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_zero_one_pow 0, integral_zero_one_pow 1, integral_zero_one_pow 2,
    integral_zero_one_pow 3, integral_zero_one_pow 4]
  norm_num

/-- Nonvanishing of the source pairing $\langle f, \psi \rangle_{L^2(0, 1)} \ne 0$. -/
theorem inner_exampleSourceLp_exampleWeightLp_ne_zero :
    ⟪exampleSourceLp, exampleWeightLp⟫_ℝ ≠ 0 := by
  rw [inner_exampleSourceLp_exampleWeightLp]
  norm_num

end ConcreteIntervalFunctions

/-! ### 3. Shifted Fractional Evolution Problem and Nonuniqueness Witness -/

section ShiftedEvolutionAndWitness

/-- Solution predicate for the nonzero-initial fractional evolution Cauchy problem
$\partial_t^\alpha (u(t) - a) = -A u(t) + p(t) f$ with $u - a \in H_\alpha(0, T; X)$ and
$u \in L^2(0, T; \mathcal{D}(A))$. -/
def IsShiftedFractionalEvolutionSol {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] (A : X →ₗ.[𝕜] X) (α T : ℝ) (a f : X) (p : ℝ → 𝕜)
    (u : ℝ → X) : Prop :=
  let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  MemRLSobolev α T (fun t ↦ u t - a) ∧ ∃ w : ℝ → X, MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t) ∧
    rlDeriv α T (fun t ↦ u t - a) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ -w t + (p t) • f

/-- Definitional unfolding of `Papers.«arxiv-2606.31113».IsShiftedFractionalEvolutionSol`. -/
lemma isShiftedFractionalEvolutionSol_def {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] (A : X →ₗ.[𝕜] X) (α T : ℝ) (a f : X) (p : ℝ → 𝕜) (u : ℝ → X) :
    IsShiftedFractionalEvolutionSol A α T a f p u ↔
      let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
      MemRLSobolev α T (fun t ↦ u t - a) ∧ ∃ w : ℝ → X, MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t) ∧
        rlDeriv α T (fun t ↦ u t - a) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ -w t + (p t) • f :=
  Iff.rfl

/-- Unfolding equivalence for `Papers.«arxiv-2606.31113».IsShiftedFractionalEvolutionSol`. -/
@[simp, grind =]
theorem isShiftedFractionalEvolutionSol_iff {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] {A : X →ₗ.[𝕜] X} {α T : ℝ} {a f : X} {p : ℝ → 𝕜} {u : ℝ → X} :
    IsShiftedFractionalEvolutionSol A α T a f p u ↔
      let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
      MemRLSobolev α T (fun t ↦ u t - a) ∧ ∃ w : ℝ → X, MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t) ∧
        rlDeriv α T (fun t ↦ u t - a) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ -w t + (p t) • f :=
  Iff.rfl

/-- Unfolding equivalence for `Papers.«arxiv-2606.31113».IsShiftedFractionalEvolutionSol` with a
compatible `[NormedSpace ℝ X]` instance. -/
theorem isShiftedFractionalEvolutionSol_iff_of_normedSpace {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    {A : X →ₗ.[𝕜] X} {α T : ℝ} {a f : X} {p : ℝ → 𝕜} {u : ℝ → X} :
    IsShiftedFractionalEvolutionSol A α T a f p u ↔
      MemRLSobolev α T (fun t ↦ u t - a) ∧ ∃ w : ℝ → X, MemLp w 2 (volume.restrict (Ioo 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ ht : u t ∈ A.domain, A ⟨u t, ht⟩ = w t) ∧
        rlDeriv α T (fun t ↦ u t - a) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ -w t + (p t) • f := by
  rw [isShiftedFractionalEvolutionSol_def]
  simp +instances only [NormedSpace.restrictScalars_eq]

/-- At zero initial datum $a = 0$, `IsShiftedFractionalEvolutionSol` reduces identically to
`IsFractionalEvolutionSol`. -/
@[grind =]
theorem isShiftedFractionalEvolutionSol_zero_iff {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [InnerProductSpace 𝕜 X] {A : X →ₗ.[𝕜] X} {α T : ℝ} {f : X} {p : ℝ → 𝕜} {u : ℝ → X} :
    IsShiftedFractionalEvolutionSol A α T 0 f p u ↔ IsFractionalEvolutionSol A α T f p u := by
  rw [isShiftedFractionalEvolutionSol_def, isFractionalEvolutionSol_def]
  simp only [sub_zero]

/-- Fractional eigenfunction integration identity on $[0, \infty)$: for $\alpha > 0$ and
$t \ge 0$, $I_{0^+}^\alpha[s \mapsto E_\alpha(s^\alpha)](t) = E_\alpha(t^\alpha) - 1$. -/
theorem riemannLiouvilleIntegral_mittagLefflerOne_rpow {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    riemannLiouvilleIntegral α 0 (fun s : ℝ ↦ Real.mittagLefflerOne α (s ^ α)) t =
      Real.mittagLefflerOne α (t ^ α) - 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [riemannLiouvilleIntegral_same, Real.zero_rpow hα.ne', Real.mittagLefflerOne_zero, sub_self]
  · have hfun : (fun s : ℝ ↦ Real.mittagLefflerOne α (s ^ α)) =
        fun s : ℝ ↦ s ^ ((1 : ℝ) - 1) * Real.mittagLeffler α 1 (1 * s ^ α) := by
      ext s
      rw [sub_self, Real.rpow_zero, one_mul, one_mul, Real.mittagLefflerOne_def]
    have hshift := Real.mul_mittagLeffler_add_left hα 1 (t ^ α)
    rw [Real.Gamma_one, inv_one] at hshift
    rw [hfun, Real.riemannLiouvilleIntegral_rpow_mul_mittagLeffler hα hα zero_lt_one 1 ht_pos]
    simp only [add_sub_cancel_right, one_mul, Real.mittagLefflerOne_def]
    exact hshift

private lemma one_le_mittagLefflerOne_of_nonneg {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    1 ≤ Real.mittagLefflerOne α x := by
  have hsum := Real.hasSum_mittagLeffler hα 1 x
  rw [← Real.mittagLefflerOne_def] at hsum
  have hle := sum_le_hasSum ({0} : Finset ℕ) (fun n _ ↦
    div_nonneg (pow_nonneg hx n) (Real.Gamma_pos_of_pos (by positivity)).le) hsum
  simpa [Real.Gamma_one] using hle

/-- For every $\alpha > 0$ and $T > 0$, $p(t) = E_\alpha(t^\alpha)$ and
$u(t) = p(t) \cdot g$ solve `IsShiftedFractionalEvolutionSol` for
`negDirichletLaplacianL2 (intervalDomain 0 1)` with initial value `exampleInitialLp` and source
`exampleSourceLp`. -/
theorem isShiftedFractionalEvolutionSol_example {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    let p : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne α (t ^ α)
    let u : ℝ → Lp ℝ 2 (volume.restrict
        (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1)))) :=
      fun t ↦ p t • exampleInitialLp
    IsShiftedFractionalEvolutionSol
      (negDirichletLaplacianL2 (TauCeti.PDE.intervalDomain 0 1))
      α T exampleInitialLp exampleSourceLp p u := by
  intro p u
  let X := Lp ℝ 2 (volume.restrict
    (TauCeti.PDE.intervalDomain 0 1 : Set (EuclideanSpace ℝ (Fin 1))))
  let A := negDirichletLaplacianL2 (TauCeti.PDE.intervalDomain 0 1)
  have hvol : Fact (volume (Ioo 0 T) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hp_cont : ContinuousOn p (Icc 0 T) :=
    (Real.contDiff_mittagLefflerOne hα).continuous.comp_continuousOn
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.le)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  have hp_mem : MemLp p 2 (volume.restrict (Ioo 0 T)) := by
    refine MemLp.of_bound
      ((hp_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hM t (Ioo_subset_Icc_self ht)
  let L_g : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight exampleInitialLp
  let v : ℝ → X := fun t ↦ p t • exampleInitialLp
  have hv_mem : MemLp v 2 (volume.restrict (Ioo 0 T)) := L_g.comp_memLp' hp_mem
  have hp_int : IntegrableOn p (Ioo 0 T) := hp_mem.integrable one_le_two
  have hrl_smul : riemannLiouvilleIntegral α 0 v =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ riemannLiouvilleIntegral α 0 p t • exampleInitialLp := by
    have hv_eq : v = fun t ↦ L_g (p t) := rfl
    have hk_int : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) / Real.Gamma α) (Ioo 0 T) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).div_const (Real.Gamma α)
    rw [hv_eq, ← causalConv_rpow_div_gamma_eq_riemannLiouvilleIntegral]
    exact causalConv_clm_comp_ae L_g hk_int hp_int
  have hu_sub_ae : (fun t ↦ u t - exampleInitialLp) =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral α 0 v := by
    filter_upwards [hrl_smul, ae_restrict_mem measurableSet_Ioo] with t ht_smul ht
    rw [ht_smul, riemannLiouvilleIntegral_mittagLefflerOne_rpow hα ht.1.le, sub_smul, one_smul]
  have hu_sob : MemRLSobolev α T (fun t ↦ u t - exampleInitialLp) :=
    ⟨v, hv_mem, hu_sub_ae⟩
  have hrl_deriv : rlDeriv α T (fun t ↦ u t - exampleInitialLp) =ᵐ[volume.restrict (Ioo 0 T)] v :=
    (rlDeriv_eq_iff_ae hα hu_sob hv_mem).mpr hu_sub_ae
  let d : X := exampleSourceLp - exampleInitialLp
  let L_d : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  let w : ℝ → X := fun t ↦ p t • d
  have hw_mem : MemLp w 2 (volume.restrict (Ioo 0 T)) := L_d.comp_memLp' hp_mem
  rw [isShiftedFractionalEvolutionSol_iff_of_normedSpace]
  refine ⟨hu_sob, w, hw_mem, ?_, ?_⟩
  · filter_upwards with t
    have ht_dom : u t ∈ A.domain := A.domain.smul_mem (p t) exampleInitialLp_mem_domain
    refine ⟨ht_dom, ?_⟩
    have hsub : (⟨u t, ht_dom⟩ : A.domain) =
        p t • ⟨exampleInitialLp, exampleInitialLp_mem_domain⟩ := rfl
    rw [hsub, A.map_smul, negDirichletLaplacianL2_exampleInitialLp]
  · filter_upwards [hrl_deriv] with t ht
    rw [ht]
    dsimp only [v, w, d]
    rw [smul_sub]
    abel

/-- **Concrete Nonzero-Initial-Data Counterexample** (`main.tex`,
Section 1, lines 326--407): on $X = L^2(0, 1)$ with the positive-definite self-adjoint Dirichlet
Laplacian $A = -\Delta_{D,2}$ (`negDirichletLaplacianL2 (intervalDomain 0 1)`), for every
$\alpha \in (0, 1)$ and $T > 0$, the explicit nonzero initial function $a(x) = x(1 - x)$, spatial
source $f(x) = x(1 - x) + 2$, weight $\psi(x) = 1 - 5 x(1 - x)$, time factor
$p(t) = E_\alpha(t^\alpha)$, and solution $u(x, t) = E_\alpha(t^\alpha) a(x)$ satisfy the
nonzero-initial fractional evolution problem on $(0, T)$ with $\langle f, \psi \rangle_{L^2(0, 1)}
= 1 / 3 \ne 0$, $a \ne 0$, $p \in C([0, T])$ with $p(t) \ge 1$ on $[0, \infty)$ ($p \ne 0$), and
yet $\langle u(t), \psi \rangle_{L^2(0, 1)} = 0$ for all $t \in \mathbb{R}$. -/
theorem nonzero_initial_nonuniqueness_example {α T : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hT : 0 < T) :
    let Ω := TauCeti.PDE.intervalDomain 0 1
    let A := negDirichletLaplacianL2 Ω
    let a := exampleInitialLp
    let f := exampleSourceLp
    let ψ := exampleWeightLp
    let p : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne α (t ^ α)
    let u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
      fun t ↦ p t • a
    IsSelfAdjoint A ∧
      A.IsPositiveDefinite ∧
      A.HasCompactInverse ∧
      IsShiftedFractionalEvolutionSol A α T a f p u ∧
      ContinuousOn p (Icc 0 T) ∧
      (∀ t ∈ Ici (0 : ℝ), 1 ≤ p t) ∧
      p ≠ 0 ∧
      a ≠ 0 ∧
      ⟪f, ψ⟫_ℝ = 1 / 3 ∧
      ⟪f, ψ⟫_ℝ ≠ 0 ∧
      ∀ t : ℝ, ⟪u t, ψ⟫_ℝ = 0 := by
  intro Ω A a f ψ p u
  have hp_ge : ∀ t ∈ Ici (0 : ℝ), 1 ≤ p t := fun t ht ↦
    one_le_mittagLefflerOne_of_nonneg hα.1 (Real.rpow_nonneg ht _)
  have hp_ne : p ≠ 0 := by
    intro hp0
    have h1 : (1 : ℝ) ≤ p 0 := hp_ge 0 (mem_Ici.mpr le_rfl)
    rw [hp0, Pi.zero_apply] at h1
    linarith
  refine ⟨isSelfAdjoint_negDirichletLaplacianL2 Ω,
    isPositiveDefinite_negDirichletLaplacianL2 0 1,
    hasCompactInverse_negDirichletLaplacianL2 0 1,
    isShiftedFractionalEvolutionSol_example hα.1 hT,
    (Real.contDiff_mittagLefflerOne hα.1).continuous.comp_continuousOn
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα.1.le),
    hp_ge, hp_ne, exampleInitialLp_ne_zero,
    inner_exampleSourceLp_exampleWeightLp,
    inner_exampleSourceLp_exampleWeightLp_ne_zero,
    fun t ↦ ?_⟩
  dsimp only [u]
  rw [real_inner_smul_left, inner_exampleInitialLp_exampleWeightLp, mul_zero]

end ShiftedEvolutionAndWitness

end Papers.arxiv_2606_31113
