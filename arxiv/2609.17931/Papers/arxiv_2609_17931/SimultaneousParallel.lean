module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Burçin Doğan, "Parallel Radical and Screen
   Distributions on Lightlike Hypersurfaces of Indefinite Statistical Manifolds", arXiv:2609.17931
   (v1), https://arxiv.org/abs/2609.17931. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17931.ParallelDistributions

/-!
# Simultaneous Parallelism, Difference Tensor Splitting, and Connection Decomposition

This module formalizes simultaneous parallelism of the radical and screen distributions, the
block decomposition of the tangential difference tensor `K`, and the explicit connection
decomposition formulas from `\label{sec:parallel}` of Burçin Doğan, *Parallel Radical and Screen
Distributions on Lightlike Hypersurfaces of Indefinite Statistical Manifolds*
(`arXiv:2609.17931v1`):
- Covariant derivatives of the screen projection `P` (`covDeriv_screenProj_formula`,
  `covDeriv_star_screenProj_formula`, `covDeriv_screenProj_mean_diff`).
- Equivalence of simultaneous parallelism of `Rad(TM)` and `S(TM)`, parallelism of `P` with respect
  to `∇` and `∇*`, vanishing of `A_ξ, A*_ξ, C, C*`, and parallelism of `P` with respect to `∇^0`
  together with `K(X, P Y) = P K(X, Y)` (`theorem_both_distributions`).
- Vanishing of the mixed radical–screen part `K(W, ξ) = K(ξ, W) = 0`, block decomposition
  `K(X, Y) = K(P X, P Y) + η(X) η(Y) K(ξ, ξ)`, and `τ - τ* = (τ(ξ) - τ*(ξ)) η`
  (`theorem_K_splitting`).
- Explicit connection decompositions for `∇` and `∇*` and covariant derivatives of the transversal
  `1`-form `η` (`corollary_connection_decomposition`).

## Main declarations

- `covDeriv_screenProj_formula`, `covDeriv_star_screenProj_formula`,
  `covDeriv_screenProj_mean_diff`.
- `theorem_both_distributions`, `theorem_K_splitting`, `corollary_connection_decomposition`.

## Source correspondence

- `Parallel_Radical_Screen_Distributions.tex`
  (`\label{sec:parallel}`):
  - `\label{thm:both-distributions}`: `covDeriv_screenProj_formula`,
    `covDeriv_star_screenProj_formula`, `covDeriv_screenProj_mean_diff`,
    `theorem_both_distributions`.
  - `\label{thm:K-splitting}`: `theorem_K_splitting`.
  - `\label{cor:connection-decomposition}`: `corollary_connection_decomposition`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module PseudoRiemannian PseudoRiemannian.LightlikeHypersurface Set
  TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2609_17931

section SimultaneousParallel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {Ebar : Type*} [NormedAddCommGroup Ebar] [NormedSpace ℝ Ebar] [FiniteDimensional ℝ Ebar]
  {Hbar : Type*} [TopologicalSpace Hbar] {Ibar : ModelWithCorners ℝ Ebar Hbar}
  {Mbar : Type*} [TopologicalSpace Mbar] [ChartedSpace Hbar Mbar] [IsManifold Ibar ∞ Mbar]
  {gbar : ContMDiffNondegenerateMetric (I := Ibar) (M := Mbar)}

private theorem tangentialDifferenceTensor_congr_right
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (X : Π y : M, TangentSpace I y)
    {Y₁ Y₂ : Π y : M, TangentSpace I y}
    (hY₁ : MDiffAt (T% Y₁) x) (hY₂ : MDiffAt (T% Y₂) x)
    (heq : Y₁ =ᶠ[𝓝 x] Y₂) :
    tangentialDifferenceTensor L covBar covBarStar hrig X Y₁ x =
      tangentialDifferenceTensor L covBar covBarStar hrig X Y₂ x := by
  let cov := L.inducedCovDeriv covBar hrig
  let covStar := L.inducedCovDeriv covBarStar hrig
  have h1 := congrArg (fun g : TangentSpace I x →L[ℝ] TangentSpace I x ↦ g (X x))
    (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY₁ hY₂ Filter.univ_mem heq)
  have h2 := congrArg (fun g : TangentSpace I x →L[ℝ] TangentSpace I x ↦ g (X x))
    (covStar.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY₁ hY₂ Filter.univ_mem heq)
  dsimp only [cov, covStar] at h1 h2
  simp only [tangentialDifferenceTensor_apply, h1, h2]

private theorem tangentialDifferenceTensor_add_right
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (X : Π y : M, TangentSpace I y)
    {Y₁ Y₂ : Π y : M, TangentSpace I y}
    (hY₁ : MDiffAt (T% Y₁) x) (hY₂ : MDiffAt (T% Y₂) x) :
    tangentialDifferenceTensor L covBar covBarStar hrig X (Y₁ + Y₂) x =
      tangentialDifferenceTensor L covBar covBarStar hrig X Y₁ x +
        tangentialDifferenceTensor L covBar covBarStar hrig X Y₂ x := by
  let cov := L.inducedCovDeriv covBar hrig
  let covStar := L.inducedCovDeriv covBarStar hrig
  have h1 := congrArg (fun g : TangentSpace I x →L[ℝ] TangentSpace I x ↦ g (X x))
    (cov.isCovariantDerivativeOnUniv.add hY₁ hY₂)
  have h2 := congrArg (fun g : TangentSpace I x →L[ℝ] TangentSpace I x ↦ g (X x))
    (covStar.isCovariantDerivativeOnUniv.add hY₁ hY₂)
  dsimp only [cov, covStar] at h1 h2
  simp only [tangentialDifferenceTensor_apply, h1, h2, add_apply]
  module

private theorem tangentialDifferenceTensor_smul_right
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    {x : M} (X : Π y : M, TangentSpace I y)
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) :
    tangentialDifferenceTensor L covBar covBarStar hrig X (f • Y) x =
      f x • tangentialDifferenceTensor L covBar covBarStar hrig X Y x := by
  have h1 :=
    (L.inducedCovDeriv covBar hrig).covariantDerivative_smul_section_apply hf hY (X x)
  have h2 :=
    (L.inducedCovDeriv covBarStar hrig).covariantDerivative_smul_section_apply hf hY (X x)
  simp only [tangentialDifferenceTensor_apply, h1, h2]
  module

/-- Covariant derivative of the screen projection `P` along `∇`:
`∇_v (P Y) - P_x (∇_v Y) = C_x(v, P_x(Y_x)) • ξ_x + η_x(Y_x) • A_{ξ, x}(v)`. -/
theorem covDeriv_screenProj_formula
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hξ : MDiffAt (T% ξ) x)
    (hN : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    L.inducedCovDeriv covBar hrig (fun y ↦ L.screenProj y (Y y)) x v -
      L.screenProj x (L.inducedCovDeriv covBar hrig Y x v) =
      L.screenSecondFundamentalForm covBarStar N x v (L.screenProj x (Y x)) • ξ x +
        L.transversalOneForm N x (Y x) • L.screenWeingartenOperator covBar hrig x v := by
  let PY : Π y : M, TangentSpace I y := fun y ↦ L.screenProj y (Y y)
  let f : M → ℝ := fun y ↦ L.transversalOneForm N y (Y y)
  have hPY : MDiffAt (T% PY) x := mdifferentiableAt_screenProj L hrig hU hx hξ hN hY
  have hf : MDifferentiableAt I 𝓘(ℝ) f x :=
    mdifferentiableAt_transversalOneForm_apply L hY hN
  have hev : Y =ᶠ[𝓝 x] PY + f • ξ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact L.eq_screenProj_add_transversalOneForm_smul hrig hy (Y y)
  let cov := L.inducedCovDeriv covBar hrig
  have hcongr := congrArg (fun g : TangentSpace I x →L[ℝ] TangentSpace I x ↦ g v)
    (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY
      (mdifferentiableAt_add_section hPY (hf.smul_section hξ)) Filter.univ_mem hev)
  have hadd := congrArg (fun g : TangentSpace I x →L[ℝ] TangentSpace I x ↦ g v)
    (cov.isCovariantDerivativeOnUniv.add hPY (hf.smul_section hξ))
  have hsmul := cov.covariantDerivative_smul_section_apply hf hξ v
  have hcovY : cov Y x v = cov PY x v + mvfderiv I f x v • ξ x + f x • cov ξ x v := by
    rw [hcongr, hadd, add_apply, hsmul]
    module
  have hP_ξ : L.screenProj x (ξ x) = 0 :=
    L.screenProj_apply_of_mem_radical (hrig.radical_mem hx)
  have hP_nabla_ξ : L.screenProj x (cov ξ x v) =
      -L.screenWeingartenOperator covBar hrig x v := by
    change L.screenProj x (L.inducedCovDeriv covBar hrig ξ x v) = _
    rw [xi_derivative L hgbar hrig hU hx hξ hN v, map_sub, map_smul, hP_ξ, smul_zero,
      sub_zero, map_neg,
      L.screenProj_apply_of_mem_screen (screenWeingartenOperator_mem_screen L covBar hrig x v)]
  have hP_nabla_PY : L.screenProj x (cov PY x v) =
      cov PY x v - L.screenSecondFundamentalForm covBarStar N x v (PY x) • ξ x := by
    have hg := screen_gauss_formula L hgbar hrig hU hx hPY hN
      (fun y _ ↦ L.screenProj_mem_screen y _) v
    rw [L.screenCovDeriv_apply] at hg
    change cov PY x v =
      L.screenProj x (cov PY x v) +
        L.screenSecondFundamentalForm covBarStar N x v (PY x) • ξ x at hg
    exact eq_sub_of_add_eq hg.symm
  have hP_nabla_Y : L.screenProj x (cov Y x v) =
      cov PY x v -
        L.screenSecondFundamentalForm covBarStar N x v (PY x) • ξ x -
        f x • L.screenWeingartenOperator covBar hrig x v := by
    rw [hcovY, map_add, map_add, map_smul, map_smul, hP_ξ, smul_zero, add_zero, hP_nabla_PY,
      hP_nabla_ξ]
    module
  change cov PY x v - L.screenProj x (cov Y x v) = _
  rw [hP_nabla_Y]
  dsimp only [PY, f]
  module

/-- Dual covariant derivative of the screen projection `P` along `∇*`:
`∇*_v (P Y) - P_x (∇*_v Y) = C*_x(v, P_x(Y_x)) • ξ_x + η_x(Y_x) • A*_{ξ, x}(v)`. -/
theorem covDeriv_star_screenProj_formula
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hgbar : gbar.AreConjugateConnections covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hξ : MDiffAt (T% ξ) x)
    (hN : MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    L.inducedCovDeriv covBarStar hrig (fun y ↦ L.screenProj y (Y y)) x v -
      L.screenProj x (L.inducedCovDeriv covBarStar hrig Y x v) =
      L.screenSecondFundamentalForm covBar N x v (L.screenProj x (Y x)) • ξ x +
        L.transversalOneForm N x (Y x) • L.screenWeingartenOperator covBarStar hrig x v :=
  covDeriv_screenProj_formula L ((gbar.areConjugateConnections_comm covBar covBarStar).mp hgbar)
    hrig hU hx hξ hN hY v

/-- Decomposition of `(∇_X P)Y` and `(∇*_X P)Y` into `(∇^0_X P)Y ± (K(X, PY) - P K(X, Y))`. -/
theorem covDeriv_screenProj_mean_diff
    (L : LightlikeHypersurface I Ibar gbar M)
    (covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y))
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (X Y : Π y : M, TangentSpace I y) (x : M) :
    (L.inducedCovDeriv covBar hrig (fun y ↦ L.screenProj y (Y y)) x (X x) -
      L.screenProj x (L.inducedCovDeriv covBar hrig Y x (X x)) =
      (meanInducedCovDeriv L covBar covBarStar hrig (fun y ↦ L.screenProj y (Y y)) x (X x) -
        L.screenProj x (meanInducedCovDeriv L covBar covBarStar hrig Y x (X x))) +
      (tangentialDifferenceTensor L covBar covBarStar hrig X (fun y ↦ L.screenProj y (Y y)) x -
        L.screenProj x (tangentialDifferenceTensor L covBar covBarStar hrig X Y x))) ∧
    (L.inducedCovDeriv covBarStar hrig (fun y ↦ L.screenProj y (Y y)) x (X x) -
      L.screenProj x (L.inducedCovDeriv covBarStar hrig Y x (X x)) =
      (meanInducedCovDeriv L covBar covBarStar hrig (fun y ↦ L.screenProj y (Y y)) x (X x) -
        L.screenProj x (meanInducedCovDeriv L covBar covBarStar hrig Y x (X x))) -
      (tangentialDifferenceTensor L covBar covBarStar hrig X (fun y ↦ L.screenProj y (Y y)) x -
        L.screenProj x (tangentialDifferenceTensor L covBar covBarStar hrig X Y x))) := by
  simp only [meanInducedCovDeriv_apply, tangentialDifferenceTensor_apply, map_smul, map_add,
    map_sub]
  constructor <;> module

/-- On an open set `U`, the following four assertions are equivalent:
1. Both `Rad(TM)` and `S(TM)` are parallel with respect to both `∇` and `∇*`;
2. The screen projection `P` is parallel with respect to both `∇` and `∇*`;
3. `A_ξ = A*_ξ = 0` and `C = C* = 0` on `TM × S(TM)`;
4. `P` is parallel with respect to `∇^0` and `K(X, P Y) = P K(X, Y)` for all `X, Y`. -/
theorem theorem_both_distributions
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U)
    (hξ : ∀ x ∈ U, MDiffAt (T% ξ) x)
    (hN : ∀ x ∈ U, MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x) :
    List.TFAE
      [ (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
          IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ∧
        (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
          IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U),
        IsParallelProjection (L.inducedCovDeriv covBar hrig) L.screenProj U ∧
        IsParallelProjection (L.inducedCovDeriv covBarStar hrig) L.screenProj U,
        (∀ x ∈ U,
          L.screenWeingartenOperator covBar hrig x = 0 ∧
          L.screenWeingartenOperator covBarStar hrig x = 0) ∧
        (∀ x ∈ U, ∀ (u : TangentSpace I x) {w : TangentSpace I x}, w ∈ L.screen x →
          L.screenSecondFundamentalForm covBarStar N x u w = 0 ∧
          L.screenSecondFundamentalForm covBar N x u w = 0),
        IsParallelProjection (meanInducedCovDeriv L covBar covBarStar hrig) L.screenProj U ∧
        ∀ x ∈ U, ∀ (X Y : Π y : M, TangentSpace I y), MDiffAt (T% Y) x →
          tangentialDifferenceTensor L covBar covBarStar hrig X
            (fun y ↦ L.screenProj y (Y y)) x =
          L.screenProj x (tangentialDifferenceTensor L covBar covBarStar hrig X Y x) ] := by
  have h13 :
      ((IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
          IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ∧
        (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
          IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U)) ↔
      ((∀ x ∈ U,
          L.screenWeingartenOperator covBar hrig x = 0 ∧
          L.screenWeingartenOperator covBarStar hrig x = 0) ∧
        (∀ x ∈ U, ∀ (u : TangentSpace I x) {w : TangentSpace I x}, w ∈ L.screen x →
          L.screenSecondFundamentalForm covBarStar N x u w = 0 ∧
          L.screenSecondFundamentalForm covBar N x u w = 0)) :=
    and_congr
      ((theorem_radical_both L hstat hrig hU hξ hN).out 1 2)
      ((theorem_screen_both L hstat hrig hU hξ hN).out 1 2)
  have h23 :
      (IsParallelProjection (L.inducedCovDeriv covBar hrig) L.screenProj U ∧
        IsParallelProjection (L.inducedCovDeriv covBarStar hrig) L.screenProj U) ↔
      ((∀ x ∈ U,
          L.screenWeingartenOperator covBar hrig x = 0 ∧
          L.screenWeingartenOperator covBarStar hrig x = 0) ∧
        (∀ x ∈ U, ∀ (u : TangentSpace I x) {w : TangentSpace I x}, w ∈ L.screen x →
          L.screenSecondFundamentalForm covBarStar N x u w = 0 ∧
          L.screenSecondFundamentalForm covBar N x u w = 0)) := by
    constructor
    · rintro ⟨hP, hPstar⟩
      refine ⟨fun x hx ↦ ?_, fun x hx u w hw ↦ ?_⟩
      · refine ⟨?_, ?_⟩
        · ext v
          have h1 := covDeriv_screenProj_formula L hstat.areConjugate hrig hU hx
            (hξ x hx) (hN x hx) (hξ x hx) v
          rw [hP hx (hξ x hx) v, sub_self,
            L.screenProj_apply_of_mem_radical (hrig.radical_mem hx),
            map_zero, zero_smul, zero_add,
            L.transversalOneForm_apply_radical_section hrig hx, one_smul] at h1
          exact h1.symm
        · ext v
          have h1 := covDeriv_star_screenProj_formula L hstat.areConjugate hrig hU hx
            (hξ x hx) (hN x hx) (hξ x hx) v
          rw [hPstar hx (hξ x hx) v, sub_self,
            L.screenProj_apply_of_mem_radical (hrig.radical_mem hx),
            map_zero, zero_smul, zero_add,
            L.transversalOneForm_apply_radical_section hrig hx, one_smul] at h1
          exact h1.symm
      · have hW := mdifferentiableAt_screenLocalSection L hrig hU hx (hξ x hx) (hN x hx) w
        have hWx := screenLocalSection_apply_self L hw
        refine ⟨?_, ?_⟩
        · have h1 := covDeriv_screenProj_formula L hstat.areConjugate hrig hU hx
            (hξ x hx) (hN x hx) hW u
          rw [hP hx hW u, sub_self, hWx, L.screenProj_apply_of_mem_screen hw,
            L.transversalOneForm_apply_of_mem_screen hrig hx hw, zero_smul, add_zero] at h1
          have hη := congrArg (L.transversalOneForm N x) h1.symm
          simp only [map_smul, L.transversalOneForm_apply_radical_section hrig hx,
            smul_eq_mul, mul_one, map_zero] at hη
          exact hη
        · have h1 := covDeriv_star_screenProj_formula L hstat.areConjugate hrig hU hx
            (hξ x hx) (hN x hx) hW u
          rw [hPstar hx hW u, sub_self, hWx, L.screenProj_apply_of_mem_screen hw,
            L.transversalOneForm_apply_of_mem_screen hrig hx hw, zero_smul, add_zero] at h1
          have hη := congrArg (L.transversalOneForm N x) h1.symm
          simp only [map_smul, L.transversalOneForm_apply_radical_section hrig hx,
            smul_eq_mul, mul_one, map_zero] at hη
          exact hη
    · rintro ⟨hA, hC⟩
      refine ⟨?_, ?_⟩
      · intro x hx Y hY v
        have h1 := covDeriv_screenProj_formula L hstat.areConjugate hrig hU hx
          (hξ x hx) (hN x hx) hY v
        rw [(hC x hx v (L.screenProj_mem_screen x (Y x))).1,
          (hA x hx).1, zero_apply, zero_smul, smul_zero, add_zero] at h1
        exact sub_eq_zero.mp h1
      · intro x hx Y hY v
        have h1 := covDeriv_star_screenProj_formula L hstat.areConjugate hrig hU hx
          (hξ x hx) (hN x hx) hY v
        rw [(hC x hx v (L.screenProj_mem_screen x (Y x))).2,
          (hA x hx).2, zero_apply, zero_smul, smul_zero, add_zero] at h1
        exact sub_eq_zero.mp h1
  have h24 :
      (IsParallelProjection (L.inducedCovDeriv covBar hrig) L.screenProj U ∧
        IsParallelProjection (L.inducedCovDeriv covBarStar hrig) L.screenProj U) ↔
      (IsParallelProjection (meanInducedCovDeriv L covBar covBarStar hrig) L.screenProj U ∧
        ∀ x ∈ U, ∀ (X Y : Π y : M, TangentSpace I y), MDiffAt (T% Y) x →
          tangentialDifferenceTensor L covBar covBarStar hrig X
            (fun y ↦ L.screenProj y (Y y)) x =
          L.screenProj x (tangentialDifferenceTensor L covBar covBarStar hrig X Y x)) := by
    constructor
    · rintro ⟨hP, hPstar⟩
      refine ⟨?_, ?_⟩
      · intro x hx Y hY v
        simp only [meanInducedCovDeriv_apply, hP hx hY v, hPstar hx hY v, map_smul, map_add]
      · intro x hx X Y hY
        simp only [tangentialDifferenceTensor_apply, hP hx hY (X x), hPstar hx hY (X x),
          map_smul, map_sub]
    · rintro ⟨hP0, hKP⟩
      refine ⟨?_, ?_⟩
      · intro x hx Y hY v
        have hmd := (covDeriv_screenProj_mean_diff L covBar covBarStar hrig
          (coordConstVectorField x v) Y x).1
        rw [coordConstVectorField_self, hP0 hx hY v, sub_self,
          hKP x hx (coordConstVectorField x v) Y hY, sub_self, zero_add] at hmd
        exact sub_eq_zero.mp hmd
      · intro x hx Y hY v
        have hmd := (covDeriv_screenProj_mean_diff L covBar covBarStar hrig
          (coordConstVectorField x v) Y x).2
        rw [coordConstVectorField_self, hP0 hx hY v, sub_self,
          hKP x hx (coordConstVectorField x v) Y hY, sub_self, sub_zero] at hmd
        exact sub_eq_zero.mp hmd
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_have 2 ↔ 4 := h24
  tfae_finish

/-- Suppose that both `Rad(TM)` and `S(TM)` are parallel on an open set `U` with respect to both
`∇` and `∇*`. Then:
1. `K(W, ξ) = K(ξ, W) = 0` on `U` for every differentiable section `W` of `S(TM)`;
2. `K(X, Y) = K(P X, P Y) + η(X) η(Y) K(ξ, ξ)` on `U`, with `K(P X, P Y) ∈ S(TM)` and
   `K(ξ, ξ) ∈ Rad(TM)`;
3. `(τ - τ*)|_{S(TM)} = 0` and `τ - τ* = (τ(ξ) - τ*(ξ)) η` on `U`. -/
theorem theorem_K_splitting
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U)
    (hξ : ∀ x ∈ U, MDiffAt (T% ξ) x)
    (hN : ∀ x ∈ U, MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    (hboth :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ∧
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U)) :
    (∀ x ∈ U, ∀ {W : Π y : M, TangentSpace I y},
      MDiffAt (T% W) x → (∀ y ∈ U, W y ∈ L.screen y) →
      tangentialDifferenceTensor L covBar covBarStar hrig W ξ x = 0 ∧
      tangentialDifferenceTensor L covBar covBarStar hrig ξ W x = 0) ∧
    (∀ x ∈ U, ∀ {X Y : Π y : M, TangentSpace I y},
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
      tangentialDifferenceTensor L covBar covBarStar hrig X Y x =
        tangentialDifferenceTensor L covBar covBarStar hrig
            (fun y ↦ L.screenProj y (X y)) (fun y ↦ L.screenProj y (Y y)) x +
          (L.transversalOneForm N x (X x) * L.transversalOneForm N x (Y x)) •
            tangentialDifferenceTensor L covBar covBarStar hrig ξ ξ x) ∧
    (∀ x ∈ U, ∀ {X Y : Π y : M, TangentSpace I y},
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
      tangentialDifferenceTensor L covBar covBarStar hrig
          (fun y ↦ L.screenProj y (X y)) (fun y ↦ L.screenProj y (Y y)) x ∈ L.screen x ∧
      tangentialDifferenceTensor L covBar covBarStar hrig ξ ξ x ∈ L.radicalSubspace x) ∧
    (∀ x ∈ U,
      (∀ w ∈ L.screen x,
        L.transversalConnectionOneForm covBarStar ξ N x w -
          L.transversalConnectionOneForm covBar ξ N x w = 0) ∧
      ∀ u : TangentSpace I x,
        L.transversalConnectionOneForm covBarStar ξ N x u -
          L.transversalConnectionOneForm covBar ξ N x u =
          (L.transversalConnectionOneForm covBarStar ξ N x (ξ x) -
            L.transversalConnectionOneForm covBar ξ N x (ξ x)) *
            L.transversalOneForm N x u) := by
  have hboth_tfae := theorem_both_distributions L hstat hrig hU hξ hN
  have hrad_tfae := theorem_radical_both L hstat hrig hU hξ hN
  have hK_comm := ((hboth_tfae.out 1 4 rfl rfl).mp hboth).2
  have hA_zero := (hrad_tfae.out 1 2).mp hboth.1
  have hK_rad : ∀ x ∈ U, ∀ (X : Π y : M, TangentSpace I y),
      tangentialDifferenceTensor L covBar covBarStar hrig X ξ x ∈ L.radicalSubspace x := by
    intro x hx X
    have hP0 : (fun y ↦ L.screenProj y (ξ y)) =ᶠ[𝓝 x] (0 : Π y : M, TangentSpace I y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact L.screenProj_apply_of_mem_radical (hrig.radical_mem hy)
    have h0 : tangentialDifferenceTensor L covBar covBarStar hrig X
        (0 : Π y : M, TangentSpace I y) x = 0 := by
      simp only [tangentialDifferenceTensor_apply,
        (L.inducedCovDeriv covBar hrig).isCovariantDerivativeOnUniv.zero,
        (L.inducedCovDeriv covBarStar hrig).isCovariantDerivativeOnUniv.zero,
        zero_apply, sub_self, smul_zero]
    rw [mem_radicalSubspace_iff_screenProj_eq_zero L hrig hx,
      ← hK_comm x hx X ξ (hξ x hx),
      tangentialDifferenceTensor_congr_right L covBar covBarStar hrig X
        (mdifferentiableAt_screenProj L hrig hU hx (hξ x hx) (hN x hx) (hξ x hx))
        ((mdifferentiable_zeroSection ℝ (TangentSpace I)).mdifferentiableAt) hP0]
    exact h0
  have hmixed : ∀ x ∈ U, ∀ {W : Π y : M, TangentSpace I y},
      MDiffAt (T% W) x → (∀ y ∈ U, W y ∈ L.screen y) →
      tangentialDifferenceTensor L covBar covBarStar hrig W ξ x = 0 ∧
      tangentialDifferenceTensor L covBar covBarStar hrig ξ W x = 0 := by
    intro x hx W hW hWS
    have hPW : (fun y ↦ L.screenProj y (W y)) =ᶠ[𝓝 x] W := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact L.screenProj_apply_of_mem_screen (hWS y hy)
    have hK_in_S : tangentialDifferenceTensor L covBar covBarStar hrig ξ W x ∈ L.screen x := by
      have hcomm := hK_comm x hx ξ W hW
      rw [tangentialDifferenceTensor_congr_right L covBar covBarStar hrig ξ
        (mdifferentiableAt_screenProj L hrig hU hx (hξ x hx) (hN x hx) hW) hW hPW] at hcomm
      rw [hcomm]
      exact L.screenProj_mem_screen x _
    have hsym := tangentialDifferenceTensor_comm L hstat.isTorsionFree hstat.isTorsionFree_star
      hrig (hξ x hx) hW
    have hK_in_R :
        tangentialDifferenceTensor L covBar covBarStar hrig ξ W x ∈ L.radicalSubspace x := by
      rw [hsym]
      exact hK_rad x hx W
    have hξW0 := eq_zero_of_mem_screen_and_radical L hK_in_S hK_in_R
    exact ⟨hsym.symm.trans hξW0, hξW0⟩
  have hblock : ∀ x ∈ U, ∀ {X Y : Π y : M, TangentSpace I y},
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
      tangentialDifferenceTensor L covBar covBarStar hrig X Y x =
        tangentialDifferenceTensor L covBar covBarStar hrig
            (fun y ↦ L.screenProj y (X y)) (fun y ↦ L.screenProj y (Y y)) x +
          (L.transversalOneForm N x (X x) * L.transversalOneForm N x (Y x)) •
            tangentialDifferenceTensor L covBar covBarStar hrig ξ ξ x := by
    intro x hx X Y hX hY
    let PX : Π y : M, TangentSpace I y := fun y ↦ L.screenProj y (X y)
    let PY : Π y : M, TangentSpace I y := fun y ↦ L.screenProj y (Y y)
    let fX : M → ℝ := fun y ↦ L.transversalOneForm N y (X y)
    let fY : M → ℝ := fun y ↦ L.transversalOneForm N y (Y y)
    have hPX : MDiffAt (T% PX) x :=
      mdifferentiableAt_screenProj L hrig hU hx (hξ x hx) (hN x hx) hX
    have hPY : MDiffAt (T% PY) x :=
      mdifferentiableAt_screenProj L hrig hU hx (hξ x hx) (hN x hx) hY
    have hfX : MDifferentiableAt I 𝓘(ℝ) fX x :=
      mdifferentiableAt_transversalOneForm_apply L hX (hN x hx)
    have hfY : MDifferentiableAt I 𝓘(ℝ) fY x :=
      mdifferentiableAt_transversalOneForm_apply L hY (hN x hx)
    have hevX : X =ᶠ[𝓝 x] PX + fX • ξ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact L.eq_screenProj_add_transversalOneForm_smul hrig hy (X y)
    have hevY : Y =ᶠ[𝓝 x] PY + fY • ξ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact L.eq_screenProj_add_transversalOneForm_smul hrig hy (Y y)
    have hstep1 : tangentialDifferenceTensor L covBar covBarStar hrig X Y x =
        tangentialDifferenceTensor L covBar covBarStar hrig X PY x +
          fY x • tangentialDifferenceTensor L covBar covBarStar hrig X ξ x := by
      rw [tangentialDifferenceTensor_congr_right L covBar covBarStar hrig X hY
          (mdifferentiableAt_add_section hPY (hfY.smul_section (hξ x hx))) hevY,
        tangentialDifferenceTensor_add_right L covBar covBarStar hrig X hPY
          (hfY.smul_section (hξ x hx)),
        tangentialDifferenceTensor_smul_right L covBar covBarStar hrig X hfY (hξ x hx)]
    have hstep2 : tangentialDifferenceTensor L covBar covBarStar hrig X PY x =
        tangentialDifferenceTensor L covBar covBarStar hrig PX PY x +
          fX x • tangentialDifferenceTensor L covBar covBarStar hrig ξ PY x := by
      rw [tangentialDifferenceTensor_comm L hstat.isTorsionFree hstat.isTorsionFree_star
          hrig hX hPY,
        tangentialDifferenceTensor_congr_right L covBar covBarStar hrig PY hX
          (mdifferentiableAt_add_section hPX (hfX.smul_section (hξ x hx))) hevX,
        tangentialDifferenceTensor_add_right L covBar covBarStar hrig PY hPX
          (hfX.smul_section (hξ x hx)),
        tangentialDifferenceTensor_smul_right L covBar covBarStar hrig PY hfX (hξ x hx),
        tangentialDifferenceTensor_comm L hstat.isTorsionFree hstat.isTorsionFree_star
          hrig hPY hPX,
        tangentialDifferenceTensor_comm L hstat.isTorsionFree hstat.isTorsionFree_star
          hrig hPY (hξ x hx)]
    have hstep3 : tangentialDifferenceTensor L covBar covBarStar hrig X ξ x =
        tangentialDifferenceTensor L covBar covBarStar hrig PX ξ x +
          fX x • tangentialDifferenceTensor L covBar covBarStar hrig ξ ξ x := by
      rw [tangentialDifferenceTensor_comm L hstat.isTorsionFree hstat.isTorsionFree_star
          hrig hX (hξ x hx),
        tangentialDifferenceTensor_congr_right L covBar covBarStar hrig ξ hX
          (mdifferentiableAt_add_section hPX (hfX.smul_section (hξ x hx))) hevX,
        tangentialDifferenceTensor_add_right L covBar covBarStar hrig ξ hPX
          (hfX.smul_section (hξ x hx)),
        tangentialDifferenceTensor_smul_right L covBar covBarStar hrig ξ hfX (hξ x hx),
        tangentialDifferenceTensor_comm L hstat.isTorsionFree hstat.isTorsionFree_star
          hrig (hξ x hx) hPX]
    have hPX_ξ := (hmixed x hx hPX (fun y _ ↦ L.screenProj_mem_screen y _)).1
    have hξ_PY := (hmixed x hx hPY (fun y _ ↦ L.screenProj_mem_screen y _)).2
    rw [hstep1, hstep2, hstep3, hPX_ξ, hξ_PY, smul_zero, add_zero, zero_add]
    dsimp only [PX, PY, fX, fY]
    module
  have hmem_blocks : ∀ x ∈ U, ∀ {X Y : Π y : M, TangentSpace I y},
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
      tangentialDifferenceTensor L covBar covBarStar hrig
          (fun y ↦ L.screenProj y (X y)) (fun y ↦ L.screenProj y (Y y)) x ∈ L.screen x ∧
      tangentialDifferenceTensor L covBar covBarStar hrig ξ ξ x ∈ L.radicalSubspace x := by
    intro x hx X Y _ hY
    refine ⟨?_, hK_rad x hx ξ⟩
    rw [hK_comm x hx (fun y ↦ L.screenProj y (X y)) Y hY]
    exact L.screenProj_mem_screen x _
  have htau : ∀ x ∈ U,
      (∀ w ∈ L.screen x,
        L.transversalConnectionOneForm covBarStar ξ N x w -
          L.transversalConnectionOneForm covBar ξ N x w = 0) ∧
      ∀ u : TangentSpace I x,
        L.transversalConnectionOneForm covBarStar ξ N x u -
          L.transversalConnectionOneForm covBar ξ N x u =
          (L.transversalConnectionOneForm covBarStar ξ N x (ξ x) -
            L.transversalConnectionOneForm covBar ξ N x (ξ x)) *
            L.transversalOneForm N x u := by
    intro x hx
    have htau_S : ∀ w ∈ L.screen x,
        L.transversalConnectionOneForm covBarStar ξ N x w -
          L.transversalConnectionOneForm covBar ξ N x w = 0 := by
      intro w hw
      have hW := mdifferentiableAt_screenLocalSection L hrig hU hx (hξ x hx) (hN x hx) w
      have hWS : ∀ y ∈ U, screenLocalSection L x w y ∈ L.screen y :=
        fun y _ ↦ screenLocalSection_mem_screen L x w y
      have hWx := screenLocalSection_apply_self L hw
      have hK0 := (hmixed x hx hW hWS).1
      rw [tangentialDifferenceTensor_radical L hstat.areConjugate hrig hU hx
        (hξ x hx) (hN x hx) _, (hA_zero x hx).1, (hA_zero x hx).2, hWx] at hK0
      simp only [zero_apply, sub_self, smul_zero, zero_sub, neg_eq_zero] at hK0
      have hη := congrArg (L.transversalOneForm N x) hK0
      simp only [map_smul, L.transversalOneForm_apply_radical_section hrig hx,
        smul_eq_mul, mul_one, map_zero] at hη
      linarith
    refine ⟨htau_S, fun u ↦ ?_⟩
    have hu := L.eq_screenProj_add_transversalOneForm_smul hrig hx u
    conv_lhs => rw [hu]
    simp only [map_add, map_smul, smul_eq_mul]
    have h0 := htau_S (L.screenProj x u) (L.screenProj_mem_screen x u)
    linarith
  exact ⟨hmixed, hblock, hmem_blocks, htau⟩

/-- If both `Rad(TM)` and `S(TM)` are parallel on an open set `U` with respect to both `∇` and
`∇*`, then for every differentiable vector field `Y` and `v ∈ T_x M` (`x ∈ U`):
1. `∇_v Y = ∇^S_v (P Y) + (v(η(Y)) - τ(v) η(Y)) • ξ` and `(∇_v η)(Y) = τ(v) η(Y)`;
2. `∇*_v Y = ∇^{*S}_v (P Y) + (v(η(Y)) - τ*(v) η(Y)) • ξ` and `(∇*_v η)(Y) = τ*(v) η(Y)`. -/
theorem corollary_connection_decomposition
    (L : LightlikeHypersurface I Ibar gbar M)
    {covBar covBarStar : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)}
    (hstat : IsStatisticalManifold gbar covBar covBarStar)
    {U : Set M} {ξ : Π x : M, TangentSpace I x}
    {N : Π x : M, TangentSpace Ibar (L.immersion x)}
    (hrig : L.IsNullTransversalRigging U ξ N)
    (hU : IsOpen U)
    (hξ : ∀ x ∈ U, MDiffAt (T% ξ) x)
    (hN : ∀ x ∈ U, MDiffAt (fun y ↦ TotalSpace.mk' Ebar (L.immersion y) (N y)) x)
    (hboth :
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.radicalSubspace U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.radicalSubspace U) ∧
      (IsParallelDistribution (L.inducedCovDeriv covBar hrig) L.screen U ∧
        IsParallelDistribution (L.inducedCovDeriv covBarStar hrig) L.screen U))
    {x : M} (hx : x ∈ U)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    (L.inducedCovDeriv covBar hrig Y x v =
      L.screenCovDeriv covBar hrig (fun y ↦ L.screenProj y (Y y)) x v +
        (mvfderiv I (fun y ↦ L.transversalOneForm N y (Y y)) x v -
          L.transversalConnectionOneForm covBarStar ξ N x v *
            L.transversalOneForm N x (Y x)) • ξ x) ∧
    (L.inducedCovDeriv covBarStar hrig Y x v =
      L.screenCovDeriv covBarStar hrig (fun y ↦ L.screenProj y (Y y)) x v +
        (mvfderiv I (fun y ↦ L.transversalOneForm N y (Y y)) x v -
          L.transversalConnectionOneForm covBar ξ N x v *
            L.transversalOneForm N x (Y x)) • ξ x) ∧
    (mvfderiv I (fun y ↦ L.transversalOneForm N y (Y y)) x v -
      L.transversalOneForm N x (L.inducedCovDeriv covBar hrig Y x v) =
      L.transversalConnectionOneForm covBarStar ξ N x v *
        L.transversalOneForm N x (Y x)) ∧
    (mvfderiv I (fun y ↦ L.transversalOneForm N y (Y y)) x v -
      L.transversalOneForm N x (L.inducedCovDeriv covBarStar hrig Y x v) =
      L.transversalConnectionOneForm covBar ξ N x v *
        L.transversalOneForm N x (Y x)) := by
  have hboth_tfae := theorem_both_distributions L hstat hrig hU hξ hN
  obtain ⟨hA, hC⟩ := (hboth_tfae.out 1 3).mp hboth
  have hsingle :
      ∀ {c₁ c₂ : CovariantDerivative Ibar Ebar (fun y : Mbar ↦ TangentSpace Ibar y)},
        gbar.AreConjugateConnections c₁ c₂ →
        (L.screenWeingartenOperator c₁ hrig x = 0) →
        (L.screenSecondFundamentalForm c₂ N x v (L.screenProj x (Y x)) = 0) →
        L.inducedCovDeriv c₁ hrig Y x v =
          L.screenCovDeriv c₁ hrig (fun y ↦ L.screenProj y (Y y)) x v +
            (mvfderiv I (fun y ↦ L.transversalOneForm N y (Y y)) x v -
              L.transversalConnectionOneForm c₂ ξ N x v *
                L.transversalOneForm N x (Y x)) • ξ x := by
    intro c₁ c₂ hc hA₁ hC₁
    let PY : Π y : M, TangentSpace I y := fun y ↦ L.screenProj y (Y y)
    let f : M → ℝ := fun y ↦ L.transversalOneForm N y (Y y)
    have hPY : MDiffAt (T% PY) x :=
      mdifferentiableAt_screenProj L hrig hU hx (hξ x hx) (hN x hx) hY
    have hf : MDifferentiableAt I 𝓘(ℝ) f x :=
      mdifferentiableAt_transversalOneForm_apply L hY (hN x hx)
    have hev : Y =ᶠ[𝓝 x] PY + f • ξ := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact L.eq_screenProj_add_transversalOneForm_smul hrig hy (Y y)
    let cov := L.inducedCovDeriv c₁ hrig
    have hcongr := congrArg (fun g : TangentSpace I x →L[ℝ] TangentSpace I x ↦ g v)
      (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY
        (mdifferentiableAt_add_section hPY (hf.smul_section (hξ x hx))) Filter.univ_mem hev)
    have hadd := congrArg (fun g : TangentSpace I x →L[ℝ] TangentSpace I x ↦ g v)
      (cov.isCovariantDerivativeOnUniv.add hPY (hf.smul_section (hξ x hx)))
    have hsmul := cov.covariantDerivative_smul_section_apply hf (hξ x hx) v
    have hsg := screen_gauss_formula L hc hrig hU hx hPY (hN x hx)
      (fun y _ ↦ L.screenProj_mem_screen y _) v
    have hxi := xi_derivative L hc hrig hU hx (hξ x hx) (hN x hx) v
    change cov Y x v = _
    rw [hcongr, hadd, add_apply, hsmul]
    change cov PY x v + (f x • cov ξ x v + mvfderiv I f x v • ξ x) = _
    rw [hsg, hxi, hC₁, hA₁]
    simp only [zero_apply, neg_zero, zero_sub, zero_smul, add_zero]
    dsimp only [PY, f]
    module
  have h1 := hsingle hstat.areConjugate (hA x hx).1
    (hC x hx v (L.screenProj_mem_screen x (Y x))).1
  have h2 := hsingle ((gbar.areConjugateConnections_comm covBar covBarStar).mp hstat.areConjugate)
    (hA x hx).2 (hC x hx v (L.screenProj_mem_screen x (Y x))).2
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, map_add, map_smul, smul_eq_mul,
      L.transversalOneForm_apply_of_mem_screen hrig hx
        (screenCovDeriv_mem_screen L covBar hrig _ x v),
      L.transversalOneForm_apply_radical_section hrig hx, mul_one, zero_add]
    ring
  · rw [h2, map_add, map_smul, smul_eq_mul,
      L.transversalOneForm_apply_of_mem_screen hrig hx
        (screenCovDeriv_mem_screen L covBarStar hrig _ x v),
      L.transversalOneForm_apply_radical_section hrig hx, mul_one, zero_add]
    ring

end SimultaneousParallel

end Papers.arxiv_2609_17931

end
