module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mitsuki Nagai and Keisuke Yano, "A unified approach for estimation of unnormalized models via
Stein operators", arXiv:2610.29510 (v1), https://arxiv.org/abs/2610.29510v1. Original paper
Copyright (c) 2026 Mitsuki Nagai and Keisuke Yano, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2610_29510.DirichletForm
public import Papers.arxiv_2610_29510.RatioMatchingExamples
public import Papers.arxiv_2610_29510.ScoringRule
public import Papers.arxiv_2610_29510.SteinOperator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Local Scoring Rules on Discrete Spaces

Formalizes graph-based neighborhood operators, discrete local scoring rules, induced Stein
operators, comparison with Yang (2018), graph-connectedness `D`-kernel and Stein-pair contraction
criteria, and the pseudo-spherical score / `γ`-divergence example from Section 6.2 of Nagai and
Yano (2026), "A unified approach for estimation of unnormalized models via Stein operators"
(`arXiv:2610.29510v1`).

## Main declarations

- `Papers.arxiv_2610_29510.discreteLocalL`, `Papers.arxiv_2610_29510.discreteLocalLStar`,
  `Papers.arxiv_2610_29510.discreteLocal_isLinearOp`,
  `Papers.arxiv_2610_29510.discreteLocalLStar_isLinearOp`,
  `Papers.arxiv_2610_29510.discreteLocal_isAdjointPair`: graph neighborhood operator and its
  adjoint on `(X, Measure.count)`.
- `Papers.arxiv_2610_29510.hypercubeGraph`, `Papers.arxiv_2610_29510.hammingGraph`:
  specializations recovering the coordinate-flip operator on `{±1}^p` and off-diagonal coordinate
  marginalization on finite product spaces.
- `Papers.arxiv_2610_29510.discreteLocalH`, `Papers.arxiv_2610_29510.yang2018SteinOp`,
  `Papers.arxiv_2610_29510.yang2018Kernel`,
  `Papers.arxiv_2610_29510.discreteLocal_scoringRule_eq`,
  `Papers.arxiv_2610_29510.discreteLocal_steinOp_eq`,
  `Papers.arxiv_2610_29510.discreteLocal_steinOp_eq_yang2018`,
  `Papers.arxiv_2610_29510.discreteLocal_scoringDivergence_eq`,
  `Papers.arxiv_2610_29510.discreteLocal_dirichletForm_eq`: closed-form scoring rule, Stein
  operator, Yang (2018) kernel representation, divergence, and Dirichlet form identities.
- `Papers.arxiv_2610_29510.hasDKernel_discreteLocal`,
  `Papers.arxiv_2610_29510.isSteinPair_discreteLocal_of_strictMono`: `D`-kernel and Stein-pair
  contraction criteria on connected finite graphs.
- `Papers.arxiv_2610_29510.completeLocalL`, `Papers.arxiv_2610_29510.completeLocalLStar`,
  `Papers.arxiv_2610_29510.pseudoSphericalH`,
  `Papers.arxiv_2610_29510.pseudoSpherical_scoringRule_eq`,
  `Papers.arxiv_2610_29510.pseudoSpherical_steinOp_eq`: complete-graph-with-self-loops
  pseudo-spherical scoring rule and induced Stein operator.

## Source correspondence

- `main.tex` (`arXiv:2610.29510v1`):
  - Section 6.2:
    `\eqref{eq:NeighborhoodOperator}`, `\eqref{eq:NeigborhoodOperatorAdjoint}`, hypercube and
    Hamming neighborhood specializations, `\eqref{eq:NeighborhoodSteinOperator}`, comparison with
    Yang (2018), `\label{prp:DKernelLocalScoringRuleDiscrete}` (`hasDKernel_discreteLocal`),
    `\label{prp:SteinFormContractionLocalScoringRuleDiscrete}`
    (`isSteinPair_discreteLocal_of_strictMono`), and the pseudo-spherical score / `γ`-divergence
    example (`pseudoSpherical_steinOp_eq`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_29510

section Helpers

private lemma integrable_count_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) : Integrable f Measure.count :=
  Integrable.of_finite

private lemma integral_count_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ x, f x ∂Measure.count = ∑ x : α, f x := by
  rw [integral_fintype (integrable_count_finite f)]; simp

private lemma ae_eq_count_iff {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {f g : α → β} : (f =ᵐ[Measure.count] g) ↔ f = g := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ h ▸ EventuallyEq.rfl⟩
  by_contra hne
  have h1 : Measure.count ({x} : Set α) ≤ Measure.count {y | f y ≠ g y} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [ae_iff.mp h, Measure.count_singleton] at h1; exact absurd h1 (by simp)

private lemma piLp_sum_apply {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (∑ k ∈ s, f k) j = ∑ k ∈ s, f k j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Nonnegative orthant `[0, ∞)^m` on `EuclideanSpace ℝ (Fin m)`. -/
def nonnegOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {y | ∀ j : Fin m, 0 ≤ y j}

@[simp] theorem mem_nonnegOrthant {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    y ∈ nonnegOrthant m ↔ ∀ j : Fin m, 0 ≤ y j := by rfl

theorem convex_nonnegOrthant (m : ℕ) : Convex ℝ (nonnegOrthant m) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb _ j
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hy₁ j)) (mul_nonneg hb (hy₂ j))

private lemma isOpen_coordSet {m : ℕ} {U : Set ℝ} (hU : IsOpen U) :
    IsOpen {y : EuclideanSpace ℝ (Fin m) | ∀ j : Fin m, y j ∈ U} := by
  rw [show {y : EuclideanSpace ℝ (Fin m) | ∀ j : Fin m, y j ∈ U} =
      ⋂ j : Fin m, (fun y : EuclideanSpace ℝ (Fin m) ↦ y j) ⁻¹' U by ext y; simp]
  exact isOpen_iInter_of_finite fun j ↦ hU.preimage (EuclideanSpace.proj j).continuous

private lemma hasFDerivAt_sumCoord_at {m : ℕ} {φ φ' : ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin m)} (hφ : ∀ j : Fin m, HasDerivAt φ (φ' (y j)) (y j)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, φ (w j))
      (∑ j : Fin m, φ' (y j) • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
  convert HasFDerivAt.sum (u := Finset.univ)
    (fun j _ ↦ (hφ j).comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt)
  simp

private lemma yGrad_sumCoord_at {X : Type*} {m : ℕ}
    (H : X → EuclideanSpace ℝ (Fin m) → ℝ) {φ φ' : ℝ → ℝ}
    (hH : ∀ x w, H x w = ∑ j : Fin m, φ (w j)) (x : X)
    {y : EuclideanSpace ℝ (Fin m)} (hφ : ∀ j : Fin m, HasDerivAt φ (φ' (y j)) (y j)) :
    yGrad H x y = (WithLp.equiv 2 (Fin m → ℝ)).symm fun j ↦ φ' (y j) := by
  let g : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm fun j ↦ φ' (y j)
  have hgrad : HasGradientAt (H x) g y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfun : H x = fun w : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, φ (w j) :=
      funext (hH x)
    rw [hfun]
    convert hasFDerivAt_sumCoord_at hφ using 1
    ext v; simp [g, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  exact hgrad.gradient

private lemma yHess_sumCoord_apply_on_open {X : Type*} {m : ℕ}
    (H : X → EuclideanSpace ℝ (Fin m) → ℝ) {U : Set ℝ} (hU : IsOpen U) {φ φ' φ'' : ℝ → ℝ}
    (hH : ∀ x w, H x w = ∑ j : Fin m, φ (w j))
    (hφ : ∀ t ∈ U, HasDerivAt φ (φ' t) t)
    (x : X) {y : EuclideanSpace ℝ (Fin m)} (hyU : ∀ j : Fin m, y j ∈ U)
    (hφ' : ∀ j : Fin m, HasDerivAt φ' (φ'' (y j)) (y j))
    (v : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    yHess H x y v j = φ'' (y j) * v j := by
  let G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun w ↦ ∑ k : Fin m, φ' (w k) • EuclideanSpace.single k (1 : ℝ)
  have hev : yGrad H x =ᶠ[𝓝 y] G := by
    filter_upwards [(isOpen_coordSet hU).mem_nhds hyU] with w hw
    ext k
    rw [yGrad_sumCoord_at H hH x (fun i ↦ hφ (w i) (hw i))]
    simp [G, piLp_sum_apply, EuclideanSpace.single]
  have hG : HasFDerivAt G
      (∑ k : Fin m, (φ'' (y k) • EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
        (EuclideanSpace.single k (1 : ℝ))) y := by
    convert HasFDerivAt.sum (u := Finset.univ) fun k _ ↦
      ((hφ' k).comp_hasFDerivAt y
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt).smul_const (EuclideanSpace.single k (1 : ℝ))
    funext w; simp [G]
  rw [yHess_def, (hG.congr_of_eventuallyEq hev).fderiv, sum_apply]
  simp_rw [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  rw [piLp_sum_apply]; simp [EuclideanSpace.single]

end Helpers

/-! ### Graph Neighborhood Operators and Specializations -/

section NeighborhoodOperators

/-- Graph neighborhood operator `L f(x) = (1_{N(x)}(v) f(v))_{v ∈ X}`
(`\eqref{eq:NeighborhoodOperator}`), represented in `EuclideanSpace ℝ (Fin n)` via
`e : X ≃ Fin n`. -/
def discreteLocalL {X : Type*} {n : ℕ} (e : X ≃ Fin n) (G : SimpleGraph X) [DecidableRel G.Adj]
    (f : X → ℝ) (x : X) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ if G.Adj x (e.symm i) then f (e.symm i) else 0

theorem discreteLocalL_def {X : Type*} {n : ℕ} (e : X ≃ Fin n) (G : SimpleGraph X)
    [DecidableRel G.Adj] (f : X → ℝ) (x : X) :
    discreteLocalL e G f x =
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
        if G.Adj x (e.symm i) then f (e.symm i) else 0 := by rfl

@[simp] theorem discreteLocalL_apply {X : Type*} {n : ℕ} (e : X ≃ Fin n) (G : SimpleGraph X)
    [DecidableRel G.Adj] (f : X → ℝ) (x : X) (i : Fin n) :
    discreteLocalL e G f x i = if G.Adj x (e.symm i) then f (e.symm i) else 0 := by rfl

theorem discreteLocalL_apply_equiv {X : Type*} {n : ℕ} (e : X ≃ Fin n) (G : SimpleGraph X)
    [DecidableRel G.Adj] (f : X → ℝ) (x v : X) :
    discreteLocalL e G f x (e v) = if G.Adj x v then f v else 0 := by
  simp

/-- Adjoint graph neighborhood operator `L* V(x) = ∑_{v ∈ N(x)} V(v)_x`
(`\eqref{eq:NeigborhoodOperatorAdjoint}`). -/
def discreteLocalLStar {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n) (G : SimpleGraph X)
    [DecidableRel G.Adj] (V : X → EuclideanSpace ℝ (Fin n)) (x : X) : ℝ :=
  ∑ v : X with G.Adj x v, V v (e x)

theorem discreteLocalLStar_def {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n)
    (G : SimpleGraph X) [DecidableRel G.Adj] :
    discreteLocalLStar e G = fun V x ↦ ∑ v : X with G.Adj x v, V v (e x) := by rfl

@[simp] theorem discreteLocalLStar_apply {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n)
    (G : SimpleGraph X) [DecidableRel G.Adj] (V : X → EuclideanSpace ℝ (Fin n)) (x : X) :
    discreteLocalLStar e G V x = ∑ v : X with G.Adj x v, V v (e x) := by rfl

theorem discreteLocal_isLinearOp {X : Type*} {n : ℕ} (e : X ≃ Fin n) (G : SimpleGraph X)
    [DecidableRel G.Adj] : IsLinearOp Set.univ (discreteLocalL e G) :=
  ⟨trivial, @fun _ _ _ _ ↦ trivial, @fun _ _ _ ↦ trivial,
    @fun f g _ _ ↦ by ext x i; simp [ite_add_zero],
    @fun c f _ ↦ by
      ext x i
      simp only [Pi.smul_apply, PiLp.smul_apply, discreteLocalL_apply, smul_eq_mul]
      split_ifs <;> ring⟩

theorem discreteLocalLStar_isLinearOp {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n)
    (G : SimpleGraph X) [DecidableRel G.Adj] : IsLinearOp Set.univ (discreteLocalLStar e G) :=
  ⟨trivial, @fun _ _ _ _ ↦ trivial, @fun _ _ _ ↦ trivial,
    @fun _ _ _ _ ↦ by ext x; simp [Finset.sum_add_distrib],
    @fun _ _ _ ↦ by ext x; simp [Finset.mul_sum]⟩

/-- Adjointness of `(discreteLocalL e G, discreteLocalLStar e G)` with respect to counting measure
on `X`. -/
theorem discreteLocal_isAdjointPair {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} (e : X ≃ Fin n) (G : SimpleGraph X)
    [DecidableRel G.Adj] :
    IsAdjointPair Measure.count Set.univ (discreteLocalL e G) Set.univ
      (discreteLocalLStar e G) := by
  intro f _ V _ _ _
  rw [integral_count_eq_sum, integral_count_eq_sum]
  calc ∑ x : X, f x * discreteLocalLStar e G V x
      = ∑ x : X, ∑ v : X, if G.Adj x v then f x * V v (e x) else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [discreteLocalLStar_apply, Finset.mul_sum, Finset.sum_filter]
    _ = ∑ v : X, ∑ x : X, if G.Adj v x then f x * V v (e x) else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun x _ ↦ by
            simp only [G.adj_comm]
    _ = ∑ v : X, ⟪V v, discreteLocalL e G f v⟫_ℝ := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
            ← e.sum_comp]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [discreteLocalL_apply, e.symm_apply_apply, star_trivial]
          split_ifs <;> ring

/-- Coordinatewise formula for the Stein difference operator `D_θ f(x)` of `discreteLocalL`. -/
theorem discreteLocal_steinDiff_apply_equiv {X : Type*} {n d : ℕ} (e : X ≃ Fin n)
    (G : SimpleGraph X) [DecidableRel G.Adj]
    (p : EuclideanSpace ℝ (Fin d) → X → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (f : X → ℝ) (x v : X) :
    steinDiff (discreteLocalL e G) p θ f x (e v) =
      if G.Adj x v then (p θ v / p θ x) * (f v - f x) else 0 := by
  rw [steinDiff_def]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, discreteLocalL_apply,
    e.symm_apply_apply]
  split_ifs <;> ring

theorem discreteLocal_ratio_mem_nonnegOrthant {X : Type*} {n : ℕ} (e : X ≃ Fin n)
    (G : SimpleGraph X) [DecidableRel G.Adj] {q : X → ℝ} (hq : ∀ x, 0 < q x) (x : X) :
    (q x)⁻¹ • discreteLocalL e G q x ∈ nonnegOrthant n := by
  intro i
  simp only [PiLp.smul_apply, smul_eq_mul, discreteLocalL_apply]
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (hq x).le) (hq (e.symm i)).le
  · simp

/-- Undirected hypercube flip graph on `Fin p → Bool` with neighbor set `{x^{(j)} | j : Fin p}`. -/
def hypercubeGraph (p : ℕ) : SimpleGraph (Fin p → Bool) where
  Adj x v := ∃ j : Fin p, v = flipCoord j x
  symm := ⟨fun _ _ ⟨j, hj⟩ ↦ ⟨j, by rw [hj, flipCoord_flipCoord]⟩⟩
  loopless := ⟨fun x ⟨j, hj⟩ ↦ by
    have h := congrFun hj j
    rw [flipCoord_apply_self] at h
    cases x j <;> simp at h⟩

@[simp] theorem hypercubeGraph_adj {p : ℕ} (x v : Fin p → Bool) :
    (hypercubeGraph p).Adj x v ↔ ∃ j : Fin p, v = flipCoord j x := by rfl

instance instDecidableRelHypercubeGraphAdj (p : ℕ) : DecidableRel (hypercubeGraph p).Adj :=
  fun x v ↦ decidable_of_iff (∃ j : Fin p, v = flipCoord j x) (hypercubeGraph_adj x v).symm

private lemma flipCoord_injective_index {p : ℕ} (x : Fin p → Bool) :
    Function.Injective fun j : Fin p ↦ flipCoord j x := by
  intro j₁ j₂ h
  by_contra hne
  have hj₁ : flipCoord j₁ x j₁ = flipCoord j₂ x j₁ := congrFun h j₁
  rw [flipCoord_apply_self, flipCoord_apply_ne hne] at hj₁
  cases x j₁ <;> simp at hj₁

/-- Neighborhood sums on `hypercubeGraph p` equal coordinate-flip sums over `Fin p`. -/
theorem sum_adj_hypercubeGraph {p : ℕ} (x : Fin p → Bool) (F : (Fin p → Bool) → ℝ) :
    (∑ v : Fin p → Bool with (hypercubeGraph p).Adj x v, F v) =
      ∑ j : Fin p, F (flipCoord j x) := by
  symm
  refine Finset.sum_bij (fun (j : Fin p) _ ↦ flipCoord j x) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hypercubeGraph_adj _ _).mpr ⟨j, rfl⟩⟩
  · intro j₁ _ j₂ _ h; exact flipCoord_injective_index x h
  · intro v hv
    rcases (hypercubeGraph_adj _ _).mp (Finset.mem_filter.mp hv).2 with ⟨j, rfl⟩
    exact ⟨j, Finset.mem_univ j, rfl⟩
  · intro _ _; rfl

/-- On `hypercubeGraph p`, `discreteLocalL` evaluates at neighbor `flipCoord j x` to `flipL`. -/
theorem discreteLocalL_hypercubeGraph_apply {p n : ℕ} (e : (Fin p → Bool) ≃ Fin n)
    (f : (Fin p → Bool) → ℝ) (x : Fin p → Bool) (j : Fin p) :
    discreteLocalL e (hypercubeGraph p) f x (e (flipCoord j x)) = flipL f x j := by
  rw [discreteLocalL_apply_equiv, flipL_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd ((hypercubeGraph_adj _ _).mpr ⟨j, rfl⟩) h]

/-- Embedding `Fin p`-indexed vector fields along flipped coordinates recovers `flipLStar` from
`discreteLocalLStar` on `hypercubeGraph p`. -/
theorem discreteLocalLStar_hypercubeGraph_eq_flipLStar {p n : ℕ} (e : (Fin p → Bool) ≃ Fin n)
    (V : (Fin p → Bool) → EuclideanSpace ℝ (Fin p)) (x : Fin p → Bool) :
    discreteLocalLStar e (hypercubeGraph p)
        (fun z ↦ ∑ j : Fin p, V z j • EuclideanSpace.single (e (flipCoord j z)) (1 : ℝ)) x =
      flipLStar V x := by
  rw [discreteLocalLStar_apply, sum_adj_hypercubeGraph, flipLStar_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [piLp_sum_apply, Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro k _ hkj
    simp only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul,
      e.apply_eq_iff_eq]
    rw [ite_eq_right_iff.mpr fun hx ↦ absurd
      (flipCoord_injective_index (flipCoord j x) ((flipCoord_flipCoord j x).trans hx).symm) hkj,
      mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Connectedness of `hypercubeGraph p` for every dimension `p : ℕ`. -/
theorem hypercubeGraph_connected (p : ℕ) : (hypercubeGraph p).Connected := by
  let x₀ : Fin p → Bool := fun _ ↦ false
  have hreach : ∀ n : ℕ, ∀ y : Fin p → Bool,
      (Finset.univ.filter fun k : Fin p ↦ y k ≠ x₀ k).card = n →
        (hypercubeGraph p).Reachable y x₀ := by
    intro n; induction n with
    | zero =>
      intro y hy
      have hyx₀ : y = x₀ := by
        ext k; by_contra hne
        exact Finset.notMem_empty k (Finset.card_eq_zero.mp hy ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      rw [hyx₀]
    | succ n ih =>
      intro y hy
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
        fun k : Fin p ↦ y k ≠ x₀ k).card)
      have hj_true : y j = true := by cases h : y j <;> simp_all [x₀]
      have hsub : (Finset.univ.filter fun k : Fin p ↦ flipCoord j y k ≠ x₀ k) =
          (Finset.univ.filter fun k : Fin p ↦ y k ≠ x₀ k).erase j := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
        by_cases hkj : k = j <;> simp [flipCoord_apply_ne, hkj, hj_true, x₀]
      have hadj : (hypercubeGraph p).Adj y (flipCoord j y) :=
        (hypercubeGraph_adj _ _).mpr ⟨j, rfl⟩
      exact hadj.reachable.trans (ih (flipCoord j y) (by
        rw [hsub, Finset.card_erase_of_mem hj, hy]; omega))
  exact ⟨fun x y ↦ (hreach _ x rfl).trans (hreach _ y rfl).symm⟩

/-- Hamming graph on a finite product space `∀ j : Fin p, X j`, where two distinct configurations
are adjacent iff they agree outside a single coordinate `j`. -/
def hammingGraph {p : ℕ} (X : Fin p → Type*) : SimpleGraph (∀ j : Fin p, X j) where
  Adj x v := x ≠ v ∧ ∃ j : Fin p, ∀ k : Fin p, k ≠ j → v k = x k
  symm := ⟨fun _ _ ⟨hne, j, hj⟩ ↦ ⟨hne.symm, j, fun k hk ↦ (hj k hk).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp] theorem hammingGraph_adj {p : ℕ} {X : Fin p → Type*} (x v : ∀ j : Fin p, X j) :
    (hammingGraph X).Adj x v ↔ x ≠ v ∧ ∃ j : Fin p, ∀ k : Fin p, k ≠ j → v k = x k := by rfl

instance instDecidableRelHammingGraphAdj {p : ℕ} (X : Fin p → Type*) [∀ j, DecidableEq (X j)] :
    DecidableRel (hammingGraph X).Adj :=
  fun x v ↦ decidable_of_iff (x ≠ v ∧ ∃ j : Fin p, ∀ k : Fin p, k ≠ j → v k = x k)
    (hammingGraph_adj x v).symm

/-- On Boolean coordinates, `hammingGraph` coincides with `hypercubeGraph`. -/
theorem hammingGraph_bool_eq_hypercubeGraph (p : ℕ) :
    hammingGraph (fun _ : Fin p ↦ Bool) = hypercubeGraph p := by
  ext x v
  simp only [hammingGraph_adj, hypercubeGraph_adj]
  refine ⟨fun ⟨hne, j, hj⟩ ↦ ⟨j, ?_⟩, fun ⟨j, hv⟩ ↦ ?_⟩
  · ext k
    by_cases hkj : k = j
    · subst hkj
      rw [flipCoord_apply_self]
      have hnej : v k ≠ x k := fun heq ↦ hne (funext fun i ↦
        if hi : i = k then hi ▸ heq.symm else (hj i hi).symm)
      cases h1 : x k <;> cases h2 : v k <;> simp_all
    · rw [flipCoord_apply_ne hkj, hj k hkj]
  · refine ⟨fun hxv ↦ ?_, j, fun k hkj ↦ by rw [hv, flipCoord_apply_ne hkj]⟩
    have h := congrFun (hxv.trans hv) j
    rw [flipCoord_apply_self] at h
    cases x j <;> simp at h

/-- Neighborhood sums on `hammingGraph X` recover off-diagonal coordinate marginalizations. -/
theorem sum_adj_hammingGraph {p : ℕ} {X : Fin p → Type*} [∀ j, Fintype (X j)]
    [∀ j, DecidableEq (X j)] (x : ∀ j : Fin p, X j) (F : (∀ j : Fin p, X j) → ℝ) :
    (∑ v : ∀ j : Fin p, X j with (hammingGraph X).Adj x v, F v) =
      ∑ j : Fin p, ((∑ y : X j, F (Function.update x j y)) - F x) := by
  let S : Finset (Σ j : Fin p, X j) :=
    Finset.univ.sigma fun j : Fin p ↦ Finset.univ.erase (x j)
  have hbij : (∑ s ∈ S, F (Function.update x s.1 s.2)) =
      ∑ v : ∀ j : Fin p, X j with (hammingGraph X).Adj x v, F v := by
    refine Finset.sum_bij (fun s _ ↦ Function.update x s.1 s.2) ?_ ?_ ?_ ?_
    · intro ⟨j, y⟩ hs
      have hy : y ≠ x j := (Finset.mem_erase.mp (Finset.mem_sigma.mp hs).2).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hammingGraph_adj _ _).mpr ⟨fun h ↦ hy ?_, j, fun k hk ↦ ?_⟩⟩
      · simpa using (congrFun h j).symm
      · exact Function.update_of_ne hk y x
    · intro ⟨j₁, y₁⟩ hs₁ ⟨j₂, y₂⟩ hs₂ heq
      have hy₁ : y₁ ≠ x j₁ := (Finset.mem_erase.mp (Finset.mem_sigma.mp hs₁).2).1
      have hj : j₁ = j₂ := by
        by_contra hne
        have h1 := congrFun heq j₁
        rw [Function.update_self, Function.update_of_ne hne] at h1
        exact hy₁ h1
      subst hj
      have hy : y₁ = y₂ := by simpa using congrFun heq j₁
      subst hy; rfl
    · intro v hv
      rcases (hammingGraph_adj _ _).mp (Finset.mem_filter.mp hv).2 with ⟨hne, j, hj⟩
      have hvj : v j ≠ x j := fun heq ↦ hne (funext fun k ↦
        if hk : k = j then hk ▸ heq.symm else (hj k hk).symm)
      refine ⟨⟨j, v j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ j,
        Finset.mem_erase.mpr ⟨hvj, Finset.mem_univ _⟩⟩, ?_⟩
      ext k; by_cases hk : k = j
      · subst hk; simp
      · rw [Function.update_of_ne hk, hj k hk]
    · intro _ _; rfl
  rw [← hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have herase := Finset.sum_erase_add (s := (Finset.univ : Finset (X j)))
    (f := fun y ↦ F (Function.update x j y)) (Finset.mem_univ (x j))
  rw [Function.update_eq_self] at herase
  linarith

/-- Fiber sum of `discreteLocalL` along coordinate `j` on `hammingGraph X` equals the off-diagonal
coordinate marginalization `(∑ y : X j, f (Function.update x j y)) - f x`. -/
theorem discreteLocalL_hammingGraph_fiber_sum {p n : ℕ} {X : Fin p → Type*}
    [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] (e : (∀ j : Fin p, X j) ≃ Fin n)
    (f : (∀ j : Fin p, X j) → ℝ) (x : ∀ j : Fin p, X j) (j : Fin p) :
    (∑ y : X j, discreteLocalL e (hammingGraph X) f x (e (Function.update x j y))) =
      (∑ y : X j, f (Function.update x j y)) - f x := by
  have hterm : ∀ y : X j, discreteLocalL e (hammingGraph X) f x (e (Function.update x j y)) =
      if y = x j then 0 else f (Function.update x j y) := by
    intro y
    rw [discreteLocalL_apply_equiv]
    by_cases hy : y = x j
    · subst hy; simp [Function.update_eq_self]
    · have hadj : (hammingGraph X).Adj x (Function.update x j y) := by
        refine (hammingGraph_adj _ _).mpr
          ⟨fun h ↦ hy ?_, j, fun k hk ↦ Function.update_of_ne hk y x⟩
        simpa using (congrFun h j).symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hy]
  simp_rw [hterm]
  have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (X j)))
    (f := fun y ↦ f (Function.update x j y)) (Finset.mem_univ (x j))
  have hfilter : (∑ y : X j, if y = x j then (0 : ℝ) else f (Function.update x j y)) =
      ∑ y ∈ Finset.univ.erase (x j), f (Function.update x j y) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x j)),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_add]
    exact Finset.sum_congr rfl fun y hy ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hy).1
  rw [hfilter, ← hsplit, Function.update_eq_self]
  ring

end NeighborhoodOperators

/-! ### Graph-Based Local Scoring Rule and Comparison with Yang (2018) -/

section LocalScoringRule

/-- Separable vertex-sum generator `h(x, y) = ∑_{v ∈ X} φ(y_v)` indexed via `e : X ≃ Fin n`. -/
def discreteLocalH {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n) (φ : ℝ → ℝ)
    (_ : X) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ v : X, φ (y (e v))

theorem discreteLocalH_def {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n) (φ : ℝ → ℝ) :
    discreteLocalH e φ = fun (_ : X) (y : EuclideanSpace ℝ (Fin n)) ↦ ∑ v : X, φ (y (e v)) := by
  rfl

@[simp] theorem discreteLocalH_apply {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n) (φ : ℝ → ℝ)
    (x : X) (y : EuclideanSpace ℝ (Fin n)) :
    discreteLocalH e φ x y = ∑ v : X, φ (y (e v)) := by rfl

theorem discreteLocalH_eq_sumCoordH {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n) (φ : ℝ → ℝ)
    (x : X) (y : EuclideanSpace ℝ (Fin n)) :
    discreteLocalH e φ x y = sumCoordH φ x y := by
  rw [discreteLocalH_apply, sumCoordH_def]
  exact e.sum_comp fun i ↦ φ (y i)

theorem yGrad_discreteLocalH_apply {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n)
    {φ φ' : ℝ → ℝ} (hφ : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ (φ' t) t)
    (x : X) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ nonnegOrthant n) (i : Fin n) :
    yGrad (discreteLocalH e φ) x y i = φ' (y i) := by
  rw [yGrad_sumCoord_at (discreteLocalH e φ) (fun z w ↦ discreteLocalH_eq_sumCoordH e φ z w)
    x (fun j ↦ hφ (y j) (hy j))]
  rfl

theorem yHess_discreteLocalH_apply {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n)
    {U : Set ℝ} (hU : IsOpen U) (hIci : Set.Ici (0 : ℝ) ⊆ U)
    {φ φ' φ'' : ℝ → ℝ} (hφ : ∀ t ∈ U, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ' (φ'' t) t)
    (x : X) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ nonnegOrthant n)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    yHess (discreteLocalH e φ) x y v i = φ'' (y i) * v i :=
  yHess_sumCoord_apply_on_open (discreteLocalH e φ) hU
    (fun z w ↦ discreteLocalH_eq_sumCoordH e φ z w) hφ x
    (fun j ↦ hIci (hy j)) (fun j ↦ hφ' (y j) (hy j)) v i

theorem discreteLocalH_isDiagHess {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n)
    {U : Set ℝ} (hU : IsOpen U) (hIci : Set.Ici (0 : ℝ) ⊆ U)
    {φ φ' φ'' : ℝ → ℝ} (hφ : ∀ t ∈ U, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ' (φ'' t) t) :
    IsDiagHess (discreteLocalH (X := X) e φ) (nonnegOrthant n) :=
  (isDiagHess_iff_apply (discreteLocalH e φ) (nonnegOrthant n)).mpr fun x y hy v j ↦ by
    rw [yHess_discreteLocalH_apply e hU hIci hφ hφ' x hy v j,
      yHess_discreteLocalH_apply e hU hIci hφ hφ' x hy _ j]
    simp [EuclideanSpace.single]

theorem discreteLocalH_isNegDef {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n)
    {U : Set ℝ} (hU : IsOpen U) (hIci : Set.Ici (0 : ℝ) ⊆ U)
    {φ φ' φ'' : ℝ → ℝ} (hφ : ∀ t ∈ U, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ' (φ'' t) t)
    (hneg : ∀ t : ℝ, 0 ≤ t → φ'' t < 0) :
    IsNegDef (discreteLocalH (X := X) e φ) (nonnegOrthant n) := by
  intro x y hy v hv
  have hinner : ⟪yHess (discreteLocalH e φ) x y v, v⟫_ℝ =
      -∑ j : Fin n, (-φ'' (y j)) * (v j) ^ 2 := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [yHess_discreteLocalH_apply e hU hIci hφ hφ' x hy v j, star_trivial]; ring
  rw [hinner, neg_lt_zero]
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, v j ≠ 0 := by by_contra! h0; exact hv (by ext j; exact h0 j)
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (neg_pos.mpr (hneg (y j) (hy j))).le
    (sq_nonneg _)) ⟨j₀, Finset.mem_univ j₀,
    mul_pos (neg_pos.mpr (hneg (y j₀) (hy j₀))) (sq_pos_of_ne_zero hj₀)⟩

theorem discreteLocalH_concaveOn {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n)
    {φ φ' φ'' : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Ici 0))
    (hφ : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t : ℝ, 0 < t → HasDerivAt φ' (φ'' t) t)
    (hnonpos : ∀ t : ℝ, 0 < t → φ'' t ≤ 0) (x : X) :
    ConcaveOn ℝ (nonnegOrthant n) (discreteLocalH e φ x) := by
  have h1d : ConcaveOn ℝ (Set.Ici (0 : ℝ)) φ := by
    refine concaveOn_of_deriv2_nonpos (convex_Ici 0) hcont ?_ ?_ ?_
    · intro s (hs : s ∈ interior (Set.Ici (0 : ℝ)))
      rw [interior_Ici] at hs; exact (hφ s hs).differentiableAt.differentiableWithinAt
    · intro s (hs : s ∈ interior (Set.Ici (0 : ℝ)))
      rw [interior_Ici] at hs
      have hd1 : deriv φ =ᶠ[𝓝 s] φ' :=
        eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun u hu ↦ (hφ u hu).deriv
      exact ((hφ' s hs).differentiableAt.congr_of_eventuallyEq hd1).differentiableWithinAt
    · intro s (hs : s ∈ interior (Set.Ici (0 : ℝ)))
      rw [interior_Ici] at hs
      have hd1 : deriv φ =ᶠ[𝓝 s] φ' :=
        eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun u hu ↦ (hφ u hu).deriv
      rw [Function.iterate_succ_apply', Function.iterate_one, hd1.deriv_eq, (hφ' s hs).deriv]
      exact hnonpos s hs
  refine ⟨convex_nonnegOrthant n, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  simp only [discreteLocalH_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ ↦ by
    simpa [smul_eq_mul] using h1d.2 (hy₁ (e v)) (hy₂ (e v)) ha hb hab

/-- Explicit scoring rule formula for graph-based discrete local scoring rules. -/
theorem discreteLocal_scoringRule_eq {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n)
    (G : SimpleGraph X) [DecidableRel G.Adj] {φ φ' : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hφ : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ (φ' t) t)
    {q : X → ℝ} (hq : ∀ z, 0 < q z) (x : X) :
    unifiedScoringRule (discreteLocalL e G) (discreteLocalLStar e G) (discreteLocalH e φ) x q =
      ∑ v : X with G.Adj x v,
        (φ (q v / q x) + φ' (q x / q v) - φ' (q v / q x) * (q v / q x)) := by
  let u : X → EuclideanSpace ℝ (Fin n) := fun z ↦ (q z)⁻¹ • discreteLocalL e G q z
  have hu : ∀ z, u z ∈ nonnegOrthant n := discreteLocal_ratio_mem_nonnegOrthant e G hq
  rw [unifiedScoringRule_def]
  change discreteLocalH e φ x (u x) +
      discreteLocalLStar e G (fun z ↦ yGrad (discreteLocalH e φ) z (u z)) x -
      ⟪yGrad (discreteLocalH e φ) x (u x), u x⟫_ℝ = _
  have h1 : discreteLocalH e φ x (u x) = ∑ v : X with G.Adj x v, φ (q v / q x) := by
    rw [discreteLocalH_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [u, PiLp.smul_apply, smul_eq_mul, discreteLocalL_apply, e.symm_apply_apply]
    split_ifs
    · rw [div_eq_inv_mul]
    · simp [hφ0]
  have h2 : discreteLocalLStar e G (fun z ↦ yGrad (discreteLocalH e φ) z (u z)) x =
      ∑ v : X with G.Adj x v, φ' (q x / q v) := by
    rw [discreteLocalLStar_apply]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hadj : G.Adj v x := (G.adj_comm x v).mp (Finset.mem_filter.mp hv).2
    rw [yGrad_discreteLocalH_apply e hφ v (hu v) (e x)]
    simp [u, hadj, div_eq_inv_mul]
  have h3 : ⟪yGrad (discreteLocalH e φ) x (u x), u x⟫_ℝ =
      ∑ v : X with G.Adj x v, φ' (q v / q x) * (q v / q x) := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← e.sum_comp,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [yGrad_discreteLocalH_apply e hφ x (hu x) (e v)]
    simp only [u, PiLp.smul_apply, smul_eq_mul, discreteLocalL_apply, e.symm_apply_apply,
      star_trivial]
    split_ifs
    · rw [← div_eq_inv_mul]
    · ring
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- Explicit Stein operator formula for graph-based discrete local scoring rules
(`\eqref{eq:NeighborhoodSteinOperator}`). -/
theorem discreteLocal_steinOp_eq {X : Type*} [Fintype X] {n d : ℕ} (e : X ≃ Fin n)
    (G : SimpleGraph X) [DecidableRel G.Adj]
    {U : Set ℝ} (hU : IsOpen U) (hIci : Set.Ici (0 : ℝ) ⊆ U)
    {φ φ' φ'' : ℝ → ℝ} (hφ : ∀ t ∈ U, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ' (φ'' t) t)
    {q : EuclideanSpace ℝ (Fin d) → X → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hq : ∀ z, 0 < q θ z) (f : X → ℝ) (x : X) :
    steinOp (discreteLocalL e G) (discreteLocalLStar e G) (discreteLocalH e φ) q θ f x =
      -∑ v : X with G.Adj x v,
        (φ'' (q θ x / q θ v) * (q θ x / q θ v) +
          φ'' (q θ v / q θ x) * (q θ v / q θ x) ^ 2) * (f v - f x) := by
  let u : X → EuclideanSpace ℝ (Fin n) := fun z ↦ (q θ z)⁻¹ • discreteLocalL e G (q θ) z
  have hu : ∀ z, u z ∈ nonnegOrthant n := discreteLocal_ratio_mem_nonnegOrthant e G hq
  rw [steinOp_def]
  have h1 : discreteLocalLStar e G
      (fun z ↦ yHess (discreteLocalH e φ) z (u z)
        (steinDiff (discreteLocalL e G) q θ f z)) x =
      ∑ v : X with G.Adj x v, -(φ'' (q θ x / q θ v) * (q θ x / q θ v)) * (f v - f x) := by
    rw [discreteLocalLStar_apply]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hadj : G.Adj v x := (G.adj_comm x v).mp (Finset.mem_filter.mp hv).2
    rw [yHess_discreteLocalH_apply e hU hIci hφ hφ' v (hu v) _ (e x),
      discreteLocal_steinDiff_apply_equiv]
    simp only [u, PiLp.smul_apply, smul_eq_mul, discreteLocalL_apply, e.symm_apply_apply,
      hadj, ite_true, ← div_eq_inv_mul]
    ring
  have h2 : ⟪yHess (discreteLocalH e φ) x (u x) (steinDiff (discreteLocalL e G) q θ f x),
      u x⟫_ℝ =
      ∑ v : X with G.Adj x v, φ'' (q θ v / q θ x) * (q θ v / q θ x) ^ 2 * (f v - f x) := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← e.sum_comp,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [yHess_discreteLocalH_apply e hU hIci hφ hφ' x (hu x) _ (e v),
      discreteLocal_steinDiff_apply_equiv]
    simp only [u, PiLp.smul_apply, smul_eq_mul, discreteLocalL_apply, e.symm_apply_apply,
      star_trivial]
    split_ifs
    · rw [← div_eq_inv_mul]; ring
    · ring
  rw [h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

/-- Explicit statistical divergence formula for graph-based discrete local scoring rules. -/
theorem discreteLocal_scoringDivergence_eq {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} (e : X ≃ Fin n) (G : SimpleGraph X)
    [DecidableRel G.Adj] {φ φ' : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hφ : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ (φ' t) t)
    {qStar q : X → ℝ} (hqStar : ∀ z, 0 < qStar z) (hq : ∀ z, 0 < q z) :
    scoringDivergence Measure.count
        (unifiedScoringRule (discreteLocalL e G) (discreteLocalLStar e G) (discreteLocalH e φ))
        qStar q =
      ∑ v : X, densityExpect Measure.count qStar fun x ↦
        if G.Adj x v then
          φ (q v / q x) - φ (qStar v / qStar x) -
            φ' (q v / q x) * (q v / q x - qStar v / qStar x)
        else 0 := by
  have hexp : ∀ r : X → ℝ, (∀ z, 0 < r z) →
      densityExpect Measure.count qStar
        (fun x ↦ unifiedScoringRule (discreteLocalL e G) (discreteLocalLStar e G)
          (discreteLocalH e φ) x r) =
      ∑ x : X, ∑ v : X, if G.Adj x v then
        qStar x * (φ (r v / r x) - φ' (r v / r x) * (r v / r x - qStar v / qStar x))
      else 0 := by
    intro r hr
    rw [densityExpect_def, integral_count_eq_sum]
    simp_rw [discreteLocal_scoringRule_eq e G hφ0 hφ hr, Finset.mul_sum, Finset.sum_filter]
    have hswap : (∑ x : X, ∑ v : X, if G.Adj x v then qStar x * φ' (r x / r v) else 0) =
        ∑ x : X, ∑ v : X, if G.Adj x v then qStar v * φ' (r v / r x) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [G.adj_comm]
    have hsplit : ∀ x v : X,
        (if G.Adj x v then
          qStar x * (φ (r v / r x) + φ' (r x / r v) - φ' (r v / r x) * (r v / r x))
        else 0) =
        (if G.Adj x v then qStar x * (φ (r v / r x) - φ' (r v / r x) * (r v / r x)) else 0) +
        (if G.Adj x v then qStar x * φ' (r x / r v) else 0) := by
      intro x v; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · have hqx : qStar x ≠ 0 := (hqStar x).ne'
      field_simp [hqx]; ring
    · simp
  rw [scoringDivergence_def, hexp q hq, hexp qStar hqStar, ← Finset.sum_sub_distrib]
  simp_rw [densityExpect_def, integral_count_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> ring

/-- Explicit Dirichlet form formula for graph-based discrete local scoring rules. -/
theorem discreteLocal_dirichletForm_eq {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {n d : ℕ} (e : X ≃ Fin n) (G : SimpleGraph X)
    [DecidableRel G.Adj] {U : Set ℝ} (hU : IsOpen U) (hIci : Set.Ici (0 : ℝ) ⊆ U)
    {φ φ' φ'' : ℝ → ℝ} (hφ : ∀ t ∈ U, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ' (φ'' t) t)
    {q : EuclideanSpace ℝ (Fin d) → X → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hq : ∀ z, 0 < q θ z) (f g : X → ℝ) :
    dirichletForm Measure.count (discreteLocalL e G) (discreteLocalH e φ) q θ f g =
      -∑ v : X, densityExpect Measure.count (q θ) fun x ↦
        if G.Adj x v then
          φ'' (q θ v / q θ x) * (q θ v / q θ x) ^ 2 * (f v - f x) * (g v - g x)
        else 0 := by
  let u : X → EuclideanSpace ℝ (Fin n) := fun z ↦ (q θ z)⁻¹ • discreteLocalL e G (q θ) z
  have hu : ∀ z, u z ∈ nonnegOrthant n := discreteLocal_ratio_mem_nonnegOrthant e G hq
  rw [dirichletForm_def]
  simp_rw [densityExpect_def, integral_count_eq_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← e.sum_comp,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [yHess_discreteLocalH_apply e hU hIci hφ hφ' x (hu x) _ (e v)]
  simp only [u, star_trivial, steinDiff_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    discreteLocalL_apply, e.symm_apply_apply]
  split_ifs
  · rw [← div_eq_inv_mul]; ring
  · ring

/-- On `hypercubeGraph p` with `φ(s) = s / (4 + 4s)`, the discrete local scoring rule coincides
with the ratio-matching scoring rule of Section 5.2. -/
theorem discreteLocal_hypercubeGraph_scoringRule_eq_ratioMatching {p n : ℕ}
    (e : (Fin p → Bool) ≃ Fin n) {q : (Fin p → Bool) → ℝ} (hq : ∀ z, 0 < q z)
    (x : Fin p → Bool) :
    unifiedScoringRule (discreteLocalL e (hypercubeGraph p))
        (discreteLocalLStar e (hypercubeGraph p))
        (discreteLocalH e fun s : ℝ ↦ s / (4 + 4 * s)) x q =
      unifiedScoringRule flipL flipLStar ratioMatchingH x q := by
  have hderiv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s : ℝ ↦ s / (4 + 4 * s)) (1 / (4 * (1 + t) ^ 2)) t := by
    intro t ht
    have hd : HasDerivAt (fun s : ℝ ↦ 4 + 4 * s) (0 + 4 * 1) t :=
      (hasDerivAt_const t (4 : ℝ)).fun_add ((hasDerivAt_id t).const_mul 4)
    refine ((hasDerivAt_id t).fun_div hd (by linarith)).congr_deriv ?_
    dsimp only [id]; field_simp [show (4 : ℝ) + 4 * t ≠ 0 by linarith,
      show (1 : ℝ) + t ≠ 0 by linarith]; ring
  rw [discreteLocal_scoringRule_eq e (hypercubeGraph p) (by simp) hderiv hq x,
    sum_adj_hypercubeGraph, ratioMatching_scoringRule_eq hq x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ratioMatchingW_def]
  set a := q x; set b := q (flipCoord j x)
  have ha : a ≠ 0 := (hq x).ne'; have hb : b ≠ 0 := (hq (flipCoord j x)).ne'
  have hab : a + b ≠ 0 := (add_pos (hq x) (hq (flipCoord j x))).ne'
  rw [show 1 + a / b = (a + b) / b by field_simp; ring,
    show 1 + b / a = (a + b) / a by field_simp,
    show 4 + 4 * (b / a) = 4 * (a + b) / a by field_simp]
  field_simp; ring

/-- General discrete Stein operator form of Yang (2018):
`A f(x) = ∑_{v ∈ X} ((q(v) / q(x)) g(x, v) f(x) - g(v, x) f(v))`. -/
def yang2018SteinOp {X : Type*} [Fintype X] (q : X → ℝ) (g : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∑ v : X, ((q v / q x) * g x v * f x - g v x * f v)

theorem yang2018SteinOp_def {X : Type*} [Fintype X] (q : X → ℝ) (g : X → X → ℝ) :
    yang2018SteinOp q g = fun f x ↦ ∑ v : X, ((q v / q x) * g x v * f x - g v x * f v) := by rfl

@[simp] theorem yang2018SteinOp_apply {X : Type*} [Fintype X] (q : X → ℝ) (g : X → X → ℝ)
    (f : X → ℝ) (x : X) :
    yang2018SteinOp q g f x = ∑ v : X, ((q v / q x) * g x v * f x - g v x * f v) := by rfl

/-- Stein's identity `E_q[yang2018SteinOp q g f(X)] = 0` for any kernel `g : X → X → ℝ`. -/
theorem densityExpect_yang2018SteinOp_eq_zero {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {q : X → ℝ} (hq : ∀ x, q x ≠ 0) (g : X → X → ℝ) (f : X → ℝ) :
    densityExpect Measure.count q (yang2018SteinOp q g f) = 0 := by
  rw [densityExpect_def, integral_count_eq_sum]
  simp_rw [yang2018SteinOp_apply, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ x : X, ∑ v : X, q x * ((q v / q x) * g x v * f x)) =
      ∑ x : X, ∑ v : X, q v * (g x v * f x) :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      have hqx := hq x; field_simp [hqx]
  rw [h1, Finset.sum_comm (f := fun x v ↦ q v * (g x v * f x)), sub_self]

/-- Kernel `g_θ(x, v)` recovering `\eqref{eq:NeighborhoodSteinOperator}` inside Yang's (2018)
discrete Stein operator representation. -/
def yang2018Kernel {X : Type*} (G : SimpleGraph X) [DecidableRel G.Adj] (φ'' : ℝ → ℝ)
    (q : X → ℝ) (x v : X) : ℝ :=
  if G.Adj x v then φ'' (q v / q x) * (q v / q x) + φ'' (q x / q v) * (q x / q v) ^ 2 else 0

theorem yang2018Kernel_def {X : Type*} (G : SimpleGraph X) [DecidableRel G.Adj] (φ'' : ℝ → ℝ)
    (q : X → ℝ) :
    yang2018Kernel G φ'' q = fun x v ↦
      if G.Adj x v then φ'' (q v / q x) * (q v / q x) + φ'' (q x / q v) * (q x / q v) ^ 2
      else 0 := by rfl

@[simp] theorem yang2018Kernel_apply {X : Type*} (G : SimpleGraph X) [DecidableRel G.Adj]
    (φ'' : ℝ → ℝ) (q : X → ℝ) (x v : X) :
    yang2018Kernel G φ'' q x v =
      if G.Adj x v then φ'' (q v / q x) * (q v / q x) + φ'' (q x / q v) * (q x / q v) ^ 2
      else 0 := by rfl

/-- **Remark (Comparison with Yang 2018).** The neighborhood Stein operator
`\eqref{eq:NeighborhoodSteinOperator}` coincides with Yang's (2018) discrete Stein operator for
`yang2018Kernel G φ'' (q θ)`. -/
theorem discreteLocal_steinOp_eq_yang2018 {X : Type*} [Fintype X] {n d : ℕ} (e : X ≃ Fin n)
    (G : SimpleGraph X) [DecidableRel G.Adj]
    {U : Set ℝ} (hU : IsOpen U) (hIci : Set.Ici (0 : ℝ) ⊆ U)
    {φ φ' φ'' : ℝ → ℝ} (hφ : ∀ t ∈ U, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ' (φ'' t) t)
    {q : EuclideanSpace ℝ (Fin d) → X → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hq : ∀ z, 0 < q θ z) (f : X → ℝ) (x : X) :
    steinOp (discreteLocalL e G) (discreteLocalLStar e G) (discreteLocalH e φ) q θ f x =
      yang2018SteinOp (q θ) (yang2018Kernel G φ'' (q θ)) f x := by
  rw [discreteLocal_steinOp_eq e G hU hIci hφ hφ' hq f x, yang2018SteinOp_apply,
    ← Finset.sum_neg_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [yang2018Kernel_apply, G.adj_comm v x]
  split_ifs
  · have hqx : q θ x ≠ 0 := (hq x).ne'
    have hqv : q θ v ≠ 0 := (hq v).ne'
    field_simp [hqx, hqv]; ring
  · ring

end LocalScoringRule

/-! ### Connectedness Kernel and Stein Pair Propositions -/

section ConnectedKernelAndSteinPair

private lemma eq_of_walk_adj_eq {X : Type*} {G : SimpleGraph X} {f : X → ℝ}
    (hadj : ∀ {u v : X}, G.Adj u v → f u = f v) {x y : X} (w : G.Walk x y) :
    f x = f y := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hadj h).trans ih

private lemma const_of_connected_adj_eq {X : Type*} {G : SimpleGraph X} (hConn : G.Connected)
    {f : X → ℝ} (hadj : ∀ {u v : X}, G.Adj u v → f u = f v) :
    ∃ c : ℝ, f = fun _ ↦ c := by
  obtain ⟨x₀⟩ := hConn.nonempty
  exact ⟨f x₀, funext fun x ↦ eq_of_walk_adj_eq hadj (hConn x x₀).some⟩

/-- **Proposition.**
If `(X, G)` is connected, then the graph neighborhood operator `discreteLocalL e G` satisfies
`HasDKernel` on `(X, Measure.count)`. -/
theorem hasDKernel_discreteLocal {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {n d : ℕ} (e : X ≃ Fin n) {G : SimpleGraph X} [DecidableRel G.Adj] (hConn : G.Connected)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    (hp : ∀ θ ∈ Θ, ∀ x, 0 < p θ x) :
    HasDKernel Measure.count Θ p Set.univ (discreteLocalL e G) := by
  rw [hasDKernel_def]
  intro θ hθ f _ _
  refine ⟨fun hDf ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [ae_eq_count_iff] at hDf
    obtain ⟨c, rfl⟩ := const_of_connected_adj_eq hConn fun {u v} huv ↦ by
      have h0 : steinDiff (discreteLocalL e G) p θ f u (e v) = 0 :=
        congrArg (fun w ↦ w (e v)) (congrFun hDf u)
      rw [discreteLocal_steinDiff_apply_equiv,
        ite_eq_left_iff.mpr fun h ↦ absurd huv h] at h0
      have hdiv : p θ v / p θ u ≠ 0 := div_ne_zero (hp θ hθ v).ne' (hp θ hθ u).ne'
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hdiv)).symm
    exact ⟨c, EventuallyEq.rfl⟩
  · rw [ae_eq_count_iff] at hc; subst hc
    rw [ae_eq_count_iff]
    ext x i
    exact congrArg (fun w ↦ w i) (steinDiff_const (discreteLocal_isLinearOp e G) trivial c x)

/-- **Proposition.**
For `discreteLocalL` and `discreteLocalLStar` on a connected finite graph `(X, G)`, if
`h_{yy}(x, y)` is negative definite and diagonal on `Y` and there exists a strictly increasing
`Ψ : (0, ∞) → ℝ` with `Ψ(p_{θ*} / p_θ) ∈ F_θ` for all `θ*, θ ∈ Θ`, then `(A_θ, F_θ)` is a Stein
pair. -/
theorem isSteinPair_discreteLocal_of_strictMono {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {n d : ℕ} (e : X ≃ Fin n) {G : SimpleGraph X}
    [DecidableRel G.Adj] (hConn : G.Connected)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin n))} {h : X → EuclideanSpace ℝ (Fin n) → ℝ}
    (hp : IsParametricDensityModel Measure.count Θ p)
    (huY : ∀ θ ∈ Θ, ∀ x, (p θ x)⁻¹ • discreteLocalL e G (p θ) x ∈ Y)
    (hNegDef : IsNegDef h Y) (hDiag : IsDiagHess h Y)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) {Fθ : Set (X → ℝ)}
    (hClass : IsSteinClass Measure.count Θ p Set.univ (discreteLocalL e G) Set.univ
      (discreteLocalLStar e G) h θ Fθ)
    {Ψ : ℝ → ℝ} (hΨ : StrictMonoOn Ψ (Set.Ioi 0))
    (hΨMem : ∀ θStar ∈ Θ, (fun x ↦ Ψ (p θStar x / p θ x)) ∈ Fθ) :
    IsSteinPair Measure.count Θ (discreteLocalL e G) (discreteLocalLStar e G) h p θ Fθ := by
  intro θStar hθStar
  refine ⟨fun hZero ↦ ?_, fun hEq f hf ↦ ?_⟩
  · let r : X → ℝ := fun x ↦ p θStar x / p θ x
    let fθ : X → ℝ := fun x ↦ Ψ (r x)
    let u : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin n) :=
      fun ϑ x ↦ (p ϑ x)⁻¹ • discreteLocalL e G (p ϑ) x
    let V : X → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ yHess h x (u θ x) (steinDiff (discreteLocalL e G) p θ fθ x)
    have hadj : (∑ x : X, p θStar x * discreteLocalLStar e G V x) =
        ∑ x : X, ⟪V x, discreteLocalL e G (p θStar) x⟫_ℝ := by
      simpa only [integral_count_eq_sum] using discreteLocal_isAdjointPair e G (p θStar) trivial V
        trivial (integrable_count_finite _) (integrable_count_finite _)
    have hExp : densityExpect Measure.count (p θStar)
        (steinOp (discreteLocalL e G) (discreteLocalLStar e G) h p θ fθ) =
        ∑ x : X, p θStar x * ⟪V x, u θStar x - u θ x⟫_ℝ := by
      rw [densityExpect_def, integral_count_eq_sum]
      simp only [steinOp_def, mul_sub, Finset.sum_sub_distrib]
      rw [hadj, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hi : ⟪V x, discreteLocalL e G (p θStar) x⟫_ℝ = p θStar x * ⟪V x, u θStar x⟫_ℝ := by
        dsimp only [u]
        rw [← real_inner_smul_right, smul_smul, mul_inv_cancel₀ (hp.pos hθStar x).ne', one_smul]
      rw [hi, inner_sub_right]; ring
    have hdiag_apply := (isDiagHess_iff_apply h Y).mp hDiag
    let diagH : X → X → ℝ :=
      fun x v ↦ (yHess h x (u θ x) (EuclideanSpace.single (e v) 1)) (e v)
    have hdiag_neg : ∀ x v, diagH x v < 0 := fun x v ↦ by
      have h1 : (EuclideanSpace.single (e v) (1 : ℝ)) ≠ 0 := fun h0 ↦ by
        have := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w (e v)) h0
        simp [EuclideanSpace.single] at this
      simpa [diagH, EuclideanSpace.inner_single_right] using
        hNegDef x (u θ x) (huY θ hθ x) (EuclideanSpace.single (e v) 1) h1
    let term : X → X → ℝ := fun x v ↦
      if G.Adj x v then
        -(p θ x * diagH x v * (p θ v / p θ x) ^ 2 * (Ψ (r v) - Ψ (r x)) * (r v - r x))
      else 0
    have hterm_eq : ∀ x v,
        p θStar x * (V x (e v) * (u θStar x (e v) - u θ x (e v))) = -term x v := fun x v ↦ by
      dsimp only [V]
      rw [hdiag_apply x (u θ x) (huY θ hθ x) (steinDiff (discreteLocalL e G) p θ fθ x) (e v),
        discreteLocal_steinDiff_apply_equiv]
      have hpx : p θ x ≠ 0 := (hp.pos hθ x).ne'
      have hpv : p θ v ≠ 0 := (hp.pos hθ v).ne'
      have hpsx : p θStar x ≠ 0 := (hp.pos hθStar x).ne'
      simp only [term, diagH, u, PiLp.smul_apply, smul_eq_mul,
        discreteLocalL_apply, e.symm_apply_apply, fθ, r]
      split_ifs
      · field_simp [hpx, hpv, hpsx]
      · ring
    have hSumZero : (∑ x : X, ∑ v : X, term x v) = 0 := by
      have h0 := hZero fθ (hΨMem θStar hθStar)
      rw [hExp] at h0
      have h0' : (∑ x : X, ∑ v : X, -term x v) = 0 := by
        rw [← h0]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← e.sum_comp, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by
          rw [← hterm_eq x v]; simp only [star_trivial, PiLp.sub_apply]; ring
      have h0'' : (∑ x : X, ∑ v : X, -term x v) = -(∑ x : X, ∑ v : X, term x v) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_neg_distrib]
      linarith
    have hterm_nn : ∀ x v, 0 ≤ term x v := fun x v ↦ by
      dsimp only [term]
      split_ifs with hadj
      · have hr1 : 0 < r x := div_pos (hp.pos hθStar x) (hp.pos hθ x)
        have hr2 : 0 < r v := div_pos (hp.pos hθStar v) (hp.pos hθ v)
        have hmono : 0 ≤ (Ψ (r v) - Ψ (r x)) * (r v - r x) := by
          rcases lt_trichotomy (r x) (r v) with hlt | heq | hgt
          · exact mul_nonneg (sub_nonneg.mpr (hΨ hr1 hr2 hlt).le) (sub_nonneg.mpr hlt.le)
          · simp [heq]
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hΨ hr2 hr1 hgt).le)
              (sub_nonpos.mpr hgt.le)
        have hneg : p θ x * diagH x v * (p θ v / p θ x) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg (hp.pos hθ x) (hdiag_neg x v)).le
            (sq_nonneg _)
        nlinarith
      · exact le_rfl
    have hall0 : ∀ x v, term x v = 0 := fun x v ↦ by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun x' _ ↦
        Finset.sum_nonneg fun v' _ ↦ hterm_nn x' v')] at hSumZero
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun v' _ ↦ hterm_nn x v')).mp
        (hSumZero x (Finset.mem_univ x)) v (Finset.mem_univ v)
    obtain ⟨c, hc⟩ := const_of_connected_adj_eq hConn (f := r) fun {x v} huv ↦ by
      have htv := hall0 x v
      simp only [term, huv, ite_true] at htv
      have hprod : (p θ x * diagH x v * (p θ v / p θ x) ^ 2) *
          ((Ψ (r v) - Ψ (r x)) * (r v - r x)) = 0 := by linarith
      have hfac : p θ x * diagH x v * (p θ v / p θ x) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hp.pos hθ x).ne' (hdiag_neg x v).ne)
          (pow_ne_zero 2 (div_ne_zero (hp.pos hθ v).ne' (hp.pos hθ x).ne'))
      have hright := (mul_eq_zero.mp hprod).resolve_left hfac
      by_contra hne
      have hr1 : 0 < r x := div_pos (hp.pos hθStar x) (hp.pos hθ x)
      have hr2 : 0 < r v := div_pos (hp.pos hθStar v) (hp.pos hθ v)
      rcases lt_trichotomy (r x) (r v) with hlt | heq | hgt
      · exact absurd hright (mul_ne_zero (sub_ne_zero.mpr (hΨ hr1 hr2 hlt).ne')
          (sub_ne_zero.mpr hlt.ne'))
      · exact hne heq
      · exact absurd hright (mul_ne_zero (sub_ne_zero.mpr (hΨ hr2 hr1 hgt).ne)
          (sub_ne_zero.mpr hgt.ne))
    have hp_mul : p θStar = fun x ↦ c * p θ x :=
      funext fun x ↦ (div_eq_iff (hp.pos hθ x).ne').mp (congrFun hc x)
    have h1 : (∑ x : X, p θStar x) = 1 := by
      simpa [integral_count_eq_sum] using hp.integral_eq_one hθStar
    have h2 : (∑ x : X, p θ x) = 1 := by
      simpa [integral_count_eq_sum] using hp.integral_eq_one hθ
    have h3 : (∑ x : X, p θStar x) = c * ∑ x : X, p θ x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ congrFun hp_mul x
    rw [h1, h2, mul_one] at h3
    exact ((hp.ae_eq_iff hθStar hθ).mp (ae_eq_count_iff.mpr (funext fun x ↦ by
      rw [congrFun hp_mul x, ← h3, one_mul]))).symm
  · subst hEq
    exact densityExpect_steinOp_eq_zero hp (discreteLocal_isAdjointPair e G) hθ trivial
      (hClass.1 hf)

end ConnectedKernelAndSteinPair

/-! ### Example: Pseudo-Spherical Score and `γ`-Divergence -/

section PseudoSphericalExample

/-- Complete-neighborhood operator (`N(x) = X` for all `x`, complete graph with self-loops)
mapping `f : X → ℝ` to the full vector `(f(v))_{v ∈ X}`. -/
def completeLocalL {X : Type*} {n : ℕ} (e : X ≃ Fin n) (f : X → ℝ) (_ : X) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ f (e.symm i)

theorem completeLocalL_def {X : Type*} {n : ℕ} (e : X ≃ Fin n) :
    completeLocalL e = fun f _ ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ f (e.symm i) := by rfl

@[simp] theorem completeLocalL_apply {X : Type*} {n : ℕ} (e : X ≃ Fin n) (f : X → ℝ) (x : X)
    (i : Fin n) : completeLocalL e f x i = f (e.symm i) := by rfl

theorem completeLocalL_apply_equiv {X : Type*} {n : ℕ} (e : X ≃ Fin n) (f : X → ℝ) (x v : X) :
    completeLocalL e f x (e v) = f v := by simp

/-- Adjoint of `completeLocalL` (`N(x) = X` for all `x`): `L* V(x) = ∑_{v ∈ X} V(v)_x`. -/
def completeLocalLStar {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n)
    (V : X → EuclideanSpace ℝ (Fin n)) (x : X) : ℝ :=
  ∑ v : X, V v (e x)

theorem completeLocalLStar_def {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n) :
    completeLocalLStar e = fun V x ↦ ∑ v : X, V v (e x) := by rfl

@[simp] theorem completeLocalLStar_apply {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n)
    (V : X → EuclideanSpace ℝ (Fin n)) (x : X) :
    completeLocalLStar e V x = ∑ v : X, V v (e x) := by rfl

theorem completeLocal_isLinearOp {X : Type*} {n : ℕ} (e : X ≃ Fin n) :
    IsLinearOp Set.univ (completeLocalL e) :=
  ⟨trivial, @fun _ _ _ _ ↦ trivial, @fun _ _ _ ↦ trivial,
    @fun _ _ _ _ ↦ by ext x i; simp, @fun _ _ _ ↦ by ext x i; simp⟩

theorem completeLocalLStar_isLinearOp {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n) :
    IsLinearOp Set.univ (completeLocalLStar e) :=
  ⟨trivial, @fun _ _ _ _ ↦ trivial, @fun _ _ _ ↦ trivial,
    @fun _ _ _ _ ↦ by ext x; simp [Finset.sum_add_distrib],
    @fun _ _ _ ↦ by ext x; simp [Finset.mul_sum]⟩

theorem completeLocal_isAdjointPair {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} (e : X ≃ Fin n) :
    IsAdjointPair Measure.count Set.univ (completeLocalL e) Set.univ (completeLocalLStar e) := by
  intro f _ V _ _ _
  rw [integral_count_eq_sum, integral_count_eq_sum]
  calc ∑ x : X, f x * ∑ v : X, V v (e x)
      = ∑ v : X, ∑ x : X, f x * V v (e x) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ v : X, ⟪V v, completeLocalL e f v⟫_ℝ := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← e.sum_comp]
          simp [mul_comm]

/-- Generator `h(x, y) = -(1 / (n γ)) * (∑_{i=1}^n y_i^{1 + γ})^{1 / (1 + γ)}` recovering the
pseudo-spherical scoring rule on a finite space of cardinality `n`. -/
def pseudoSphericalH {X : Type*} (n : ℕ) (γ : ℝ) (_ : X) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(1 / ((n : ℝ) * γ)) * (∑ i : Fin n, (y i) ^ (1 + γ)) ^ (1 / (1 + γ))

theorem pseudoSphericalH_def {X : Type*} (n : ℕ) (γ : ℝ) (x : X)
    (y : EuclideanSpace ℝ (Fin n)) :
    pseudoSphericalH n γ x y =
      -(1 / ((n : ℝ) * γ)) * (∑ i : Fin n, (y i) ^ (1 + γ)) ^ (1 / (1 + γ)) := by rfl

private lemma hasFDerivAt_sum_rpow {n : ℕ} (p : ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ posOrthant n) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, (w j) ^ p)
      (∑ j : Fin n, (p * (y j) ^ (p - 1)) • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
  convert HasFDerivAt.sum (u := Finset.univ) fun j _ ↦
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hy j).ne')).comp_hasFDerivAt y
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  simp

private lemma sum_rpow_pos {n : ℕ} (p : ℝ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ posOrthant n) (i₀ : Fin n) :
    0 < ∑ j : Fin n, (y j) ^ p :=
  Finset.sum_pos' (fun j _ ↦ (Real.rpow_pos_of_pos (hy j) p).le)
    ⟨i₀, Finset.mem_univ i₀, Real.rpow_pos_of_pos (hy i₀) p⟩

theorem yGrad_pseudoSphericalH_apply {X : Type*} {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x : X) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ posOrthant n) (i : Fin n) :
    yGrad (pseudoSphericalH n γ) x y i =
      -(1 / ((n : ℝ) * γ)) *
        (∑ j : Fin n, (y j) ^ (1 + γ)) ^ (-(γ / (1 + γ))) * (y i) ^ γ := by
  let S : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ ∑ j : Fin n, (w j) ^ (1 + γ)
  have hSy : 0 < S y := sum_rpow_pos (1 + γ) hy i
  have hS : HasFDerivAt S
      (∑ j : Fin n, ((1 + γ) * (y j) ^ γ) • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
    simpa [S] using hasFDerivAt_sum_rpow (1 + γ) hy
  have hpow : HasFDerivAt (fun w ↦ (S w) ^ (1 / (1 + γ)))
      (((1 / (1 + γ)) * (S y) ^ (1 / (1 + γ) - 1)) •
        ∑ j : Fin n, ((1 + γ) * (y j) ^ γ) • EuclideanSpace.proj (𝕜 := ℝ) j) y :=
    (Real.hasDerivAt_rpow_const (p := 1 / (1 + γ)) (Or.inl hSy.ne')).comp_hasFDerivAt y hS
  have hfderiv : HasFDerivAt (pseudoSphericalH n γ x)
      (-(1 / ((n : ℝ) * γ)) • (((1 / (1 + γ)) * (S y) ^ (1 / (1 + γ) - 1)) •
        ∑ j : Fin n, ((1 + γ) * (y j) ^ γ) • EuclideanSpace.proj (𝕜 := ℝ) j)) y :=
    hpow.const_mul (-(1 / ((n : ℝ) * γ)))
  let g : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm fun j ↦
    -(1 / ((n : ℝ) * γ)) * (S y) ^ (-(γ / (1 + γ))) * (y j) ^ γ
  have hgrad : HasGradientAt (pseudoSphericalH n γ x) g y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hfderiv using 1
    ext v
    have hproj : ∀ j : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) j) v = v j := fun _ ↦ rfl
    have hexp : 1 / (1 + γ) - 1 = -(γ / (1 + γ)) := by
      have h1 : 1 + γ ≠ 0 := by linarith
      field_simp [h1]; ring
    have hmul1 : (1 / (1 + γ)) * (1 + γ) = 1 := one_div_mul_cancel (by linarith)
    simp only [g, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, smul_apply, sum_apply, hproj, smul_eq_mul, star_trivial, Finset.mul_sum, hexp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc v j * (-(1 / ((n : ℝ) * γ)) * (S y) ^ (-(γ / (1 + γ))) * (y j) ^ γ)
        = -(1 / ((n : ℝ) * γ)) * ((1 / (1 + γ)) * (1 + γ)) *
            (S y) ^ (-(γ / (1 + γ))) * (y j) ^ γ * v j := by rw [hmul1]; ring
      _ = -(1 / ((n : ℝ) * γ)) * (1 / (1 + γ) * (S y) ^ (-(γ / (1 + γ))) *
            ((1 + γ) * (y j) ^ γ * v j)) := by ring
  rw [yGrad_def, hgrad.gradient]
  rfl

theorem yHess_pseudoSphericalH_apply {X : Type*} {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x : X) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ posOrthant n)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    yHess (pseudoSphericalH n γ) x y v i =
      (1 / (n : ℝ)) * (∑ j : Fin n, (y j) ^ (1 + γ)) ^ (-(γ / (1 + γ))) *
        ((∑ j : Fin n, (y j) ^ (1 + γ))⁻¹ * (∑ j : Fin n, (y j) ^ γ * v j) * (y i) ^ γ -
          (y i) ^ (γ - 1) * v i) := by
  let S : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ ∑ j : Fin n, (w j) ^ (1 + γ)
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ ∑ k : Fin n,
      (-(1 / ((n : ℝ) * γ)) * ((S w) ^ (-(γ / (1 + γ))) * (w k) ^ γ)) •
        EuclideanSpace.single k (1 : ℝ)
  have hev : yGrad (pseudoSphericalH n γ) x =ᶠ[𝓝 y] G := by
    filter_upwards [(isOpen_posOrthant n).mem_nhds hy] with w hw
    ext k
    rw [yGrad_pseudoSphericalH_apply hγ x hw k]
    simp [G, S, piLp_sum_apply, EuclideanSpace.single, mul_assoc]
  have hSy : 0 < S y := sum_rpow_pos (1 + γ) hy i
  have hS : HasFDerivAt S
      (∑ j : Fin n, ((1 + γ) * (y j) ^ γ) • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
    simpa [S] using hasFDerivAt_sum_rpow (1 + γ) hy
  have hA : HasFDerivAt (fun w ↦ (S w) ^ (-(γ / (1 + γ))))
      (((-(γ / (1 + γ))) * (S y) ^ (-(γ / (1 + γ)) - 1)) •
        ∑ j : Fin n, ((1 + γ) * (y j) ^ γ) • EuclideanSpace.proj (𝕜 := ℝ) j) y :=
    (Real.hasDerivAt_rpow_const (p := -(γ / (1 + γ))) (Or.inl hSy.ne')).comp_hasFDerivAt y hS
  have hBk := fun k : Fin n ↦
    (Real.hasDerivAt_rpow_const (p := γ) (Or.inl (hy k).ne')).comp_hasFDerivAt y
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hck := fun k : Fin n ↦ (hA.mul (hBk k)).const_mul (-(1 / ((n : ℝ) * γ)))
  have hG : HasFDerivAt G
      (∑ k : Fin n, (-(1 / ((n : ℝ) * γ)) •
        ((S y) ^ (-(γ / (1 + γ))) • ((γ * (y k) ^ (γ - 1)) • EuclideanSpace.proj (𝕜 := ℝ) k) +
        (y k) ^ γ • (((-(γ / (1 + γ))) * (S y) ^ (-(γ / (1 + γ)) - 1)) •
          ∑ j : Fin n, ((1 + γ) * (y j) ^ γ) • EuclideanSpace.proj (𝕜 := ℝ) j))).smulRight
        (EuclideanSpace.single k (1 : ℝ))) y := by
    convert HasFDerivAt.sum (u := Finset.univ) fun k _ ↦
      (hck k).smul_const (EuclideanSpace.single k (1 : ℝ)) using 2
    · ext w k; simp [G]
    · rfl
  rw [yHess_def, (hG.congr_of_eventuallyEq hev).fderiv, sum_apply]
  simp_rw [ContinuousLinearMap.smulRight_apply]
  rw [piLp_sum_apply, Finset.sum_eq_single i]
  · have hproj : ∀ k : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) k) v = v k := fun _ ↦ rfl
    simp only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, ite_true, mul_one,
      smul_apply, add_apply, sum_apply, hproj, smul_eq_mul]
    have hpow_sub : (S y) ^ (-(γ / (1 + γ)) - 1) = (S y) ^ (-(γ / (1 + γ))) * (S y)⁻¹ := by
      rw [Real.rpow_sub hSy, Real.rpow_one, div_eq_mul_inv]
    have h1 : 1 + γ ≠ 0 := by linarith
    have hγ0 : γ ≠ 0 := hγ.ne'
    have hsum_pull : (∑ j : Fin n, (1 + γ) * (y j) ^ γ * v j) =
        (1 + γ) * ∑ j : Fin n, (y j) ^ γ * v j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpow_sub, hsum_pull]
    dsimp only [S]
    field_simp [h1, hγ0]; ring
  · intro k _ hki
    simp [EuclideanSpace.single, hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma completeLocal_sum_rpow {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n)
    {γ : ℝ} {q : X → ℝ} (hq : ∀ z, 0 < q z) (z : X) :
    (∑ i : Fin n, (((q z)⁻¹ • completeLocalL e q z) i) ^ (1 + γ)) =
      (∑ v : X, q v * (q v) ^ γ) / (q z) ^ (1 + γ) := by
  rw [← e.sum_comp, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, completeLocalL_apply, e.symm_apply_apply]
  rw [← div_eq_inv_mul, Real.div_rpow (hq v).le (hq z).le]
  congr 1
  rw [add_comm (1 : ℝ) γ, Real.rpow_add (hq v), Real.rpow_one, mul_comm]

private lemma rpow_neg_gamma_div {M a γ : ℝ} (hγ : 0 < γ) (hM : 0 < M) (ha : 0 < a) :
    (M / a ^ (1 + γ)) ^ (-(γ / (1 + γ))) = a ^ γ / M ^ (γ / (1 + γ)) := by
  have h1γ : 0 < 1 + γ := by linarith
  rw [Real.rpow_neg (div_pos hM (Real.rpow_pos_of_pos ha _)).le,
    Real.div_rpow hM.le (Real.rpow_pos_of_pos ha _).le,
    ← Real.rpow_mul ha.le, mul_div_cancel₀ _ h1γ.ne', inv_div]

/-- Explicit pseudo-spherical scoring rule formula induced by `completeLocalL`,
`completeLocalLStar`, and `pseudoSphericalH`. -/
theorem pseudoSpherical_scoringRule_eq {X : Type*} [Fintype X] {n : ℕ} (e : X ≃ Fin n)
    {γ : ℝ} (hγ : 0 < γ) {q : X → ℝ} (hq : ∀ z, 0 < q z) (x : X) :
    unifiedScoringRule (completeLocalL e) (completeLocalLStar e) (pseudoSphericalH n γ) x q =
      -(1 / γ) * ((q x) ^ γ / (∑ z : X, q z * (q z) ^ γ) ^ (γ / (1 + γ))) := by
  let u : X → EuclideanSpace ℝ (Fin n) := fun z ↦ (q z)⁻¹ • completeLocalL e q z
  have hu : ∀ z, u z ∈ posOrthant n := fun z i ↦ mul_pos (inv_pos.mpr (hq z)) (hq (e.symm i))
  let M : ℝ := ∑ z : X, q z * (q z) ^ γ
  have hM_pos : 0 < M := Finset.sum_pos'
    (fun z _ ↦ mul_nonneg (hq z).le (Real.rpow_pos_of_pos (hq z) γ).le)
    ⟨x, Finset.mem_univ x, mul_pos (hq x) (Real.rpow_pos_of_pos (hq x) γ)⟩
  have h1γ : 0 < 1 + γ := by linarith
  have hSu : ∀ z, (∑ i : Fin n, (u z i) ^ (1 + γ)) = M / (q z) ^ (1 + γ) :=
    completeLocal_sum_rpow e hq
  have hpow1 : (M / (q x) ^ (1 + γ)) ^ (1 / (1 + γ)) = M ^ (1 / (1 + γ)) / q x := by
    rw [Real.div_rpow hM_pos.le (Real.rpow_pos_of_pos (hq x) _).le,
      ← Real.rpow_mul (hq x).le, mul_one_div_cancel h1γ.ne', Real.rpow_one]
  have hpow2 : ∀ z, (M / (q z) ^ (1 + γ)) ^ (-(γ / (1 + γ))) = (q z) ^ γ / M ^ (γ / (1 + γ)) :=
    fun z ↦ rpow_neg_gamma_div hγ hM_pos (hq z)
  have hcard : Fintype.card X = n := (Fintype.card_congr e).trans (Fintype.card_fin n)
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (e x).pos).ne'
  rw [unifiedScoringRule_def]
  change pseudoSphericalH n γ x (u x) +
      completeLocalLStar e (fun z ↦ yGrad (pseudoSphericalH n γ) z (u z)) x -
      ⟪yGrad (pseudoSphericalH n γ) x (u x), u x⟫_ℝ = _
  have hEuler : pseudoSphericalH n γ x (u x) =
      ⟪yGrad (pseudoSphericalH n γ) x (u x), u x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← e.sum_comp,
      pseudoSphericalH_def, hSu x, hpow1]
    simp only [star_trivial]
    have hsum : (∑ v : X, u x (e v) * yGrad (pseudoSphericalH n γ) x (u x) (e v)) =
        -(1 / ((n : ℝ) * γ)) * (M ^ (-(γ / (1 + γ))) / q x) * M := by
      calc (∑ v : X, u x (e v) * yGrad (pseudoSphericalH n γ) x (u x) (e v))
          = ∑ v : X, (-(1 / ((n : ℝ) * γ)) * (M ^ (-(γ / (1 + γ))) / q x)) *
              (q v * (q v) ^ γ) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [yGrad_pseudoSphericalH_apply hγ x (hu x) (e v), hSu x, hpow2 x,
              Real.rpow_neg hM_pos.le]
            simp only [u, PiLp.smul_apply, smul_eq_mul, completeLocalL_apply, e.symm_apply_apply]
            rw [← div_eq_inv_mul, Real.div_rpow (hq v).le (hq x).le]
            have hqx : q x ≠ 0 := (hq x).ne'
            have hqzγ : (q x) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (hq x) γ).ne'
            field_simp [hqx, hqzγ]
        _ = -(1 / ((n : ℝ) * γ)) * (M ^ (-(γ / (1 + γ))) / q x) * M := by
            rw [← Finset.mul_sum]
    rw [hsum]
    have hM_comb : M ^ (-(γ / (1 + γ))) * M = M ^ (1 / (1 + γ)) := by
      nth_rw 2 [← Real.rpow_one M]
      rw [← Real.rpow_add hM_pos]
      congr 1; field_simp [h1γ.ne']; ring
    have hqx : q x ≠ 0 := (hq x).ne'
    calc -(1 / ((n : ℝ) * γ)) * (M ^ (1 / (1 + γ)) / q x)
        = -(1 / ((n : ℝ) * γ)) * ((M ^ (-(γ / (1 + γ))) * M) / q x) := by rw [hM_comb]
      _ = -(1 / ((n : ℝ) * γ)) * (M ^ (-(γ / (1 + γ))) / q x) * M := by field_simp [hqx]
  have hLStar : completeLocalLStar e (fun z ↦ yGrad (pseudoSphericalH n γ) z (u z)) x =
      -(1 / γ) * ((q x) ^ γ / M ^ (γ / (1 + γ))) := by
    rw [completeLocalLStar_apply]
    have hconst : ∀ z : X, yGrad (pseudoSphericalH n γ) z (u z) (e x) =
        -(1 / ((n : ℝ) * γ)) * ((q x) ^ γ / M ^ (γ / (1 + γ))) := fun z ↦ by
      rw [yGrad_pseudoSphericalH_apply hγ z (hu z) (e x), hSu z, hpow2 z]
      simp only [u, PiLp.smul_apply, smul_eq_mul, completeLocalL_apply, e.symm_apply_apply]
      rw [← div_eq_inv_mul, Real.div_rpow (hq x).le (hq z).le]
      have hqzγ : (q z) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (hq z) γ).ne'
      field_simp [hqzγ]
    simp only [hconst, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    have hγ0 : γ ≠ 0 := hγ.ne'
    field_simp [hn0, hγ0]
  linarith

/-- **Example (Pseudo-spherical score and `γ`-divergence).**
Closed-form Stein operator induced by `completeLocalL`, `completeLocalLStar`, and
`pseudoSphericalH`. -/
theorem pseudoSpherical_steinOp_eq {X : Type*} [Fintype X] {n d : ℕ} (e : X ≃ Fin n)
    {γ : ℝ} (hγ : 0 < γ) {p : EuclideanSpace ℝ (Fin d) → X → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hp : ∀ z, 0 < p θ z) (f : X → ℝ) (x : X) :
    steinOp (completeLocalL e) (completeLocalLStar e) (pseudoSphericalH n γ) p θ f x =
      ((p θ x) ^ γ / (∑ z : X, p θ z * (p θ z) ^ γ) ^ (γ / (1 + γ))) *
        ((∑ z : X, p θ z * f z * (p θ z) ^ γ) / (∑ z : X, p θ z * (p θ z) ^ γ) - f x) := by
  let u : X → EuclideanSpace ℝ (Fin n) := fun z ↦ (p θ z)⁻¹ • completeLocalL e (p θ) z
  have hu : ∀ z, u z ∈ posOrthant n := fun z i ↦ mul_pos (inv_pos.mpr (hp z)) (hp (e.symm i))
  let M : ℝ := ∑ z : X, p θ z * (p θ z) ^ γ
  let Nf : ℝ := ∑ z : X, p θ z * f z * (p θ z) ^ γ
  have hM_pos : 0 < M := Finset.sum_pos'
    (fun z _ ↦ mul_nonneg (hp z).le (Real.rpow_pos_of_pos (hp z) γ).le)
    ⟨x, Finset.mem_univ x, mul_pos (hp x) (Real.rpow_pos_of_pos (hp x) γ)⟩
  have hSu : ∀ z, (∑ i : Fin n, (u z i) ^ (1 + γ)) = M / (p θ z) ^ (1 + γ) :=
    completeLocal_sum_rpow e hp
  have hpow2 : ∀ z, (M / (p θ z) ^ (1 + γ)) ^ (-(γ / (1 + γ))) =
      (p θ z) ^ γ / M ^ (γ / (1 + γ)) :=
    fun z ↦ rpow_neg_gamma_div hγ hM_pos (hp z)
  have hInner0 : ∀ z (w : EuclideanSpace ℝ (Fin n)),
      ⟪yHess (pseudoSphericalH n γ) z (u z) w, u z⟫_ℝ = 0 := fun z w ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial]
    let Sz : ℝ := ∑ j : Fin n, (u z j) ^ (1 + γ)
    let Dw : ℝ := ∑ j : Fin n, (u z j) ^ γ * w j
    let C : ℝ := (1 / (n : ℝ)) * Sz ^ (-(γ / (1 + γ)))
    have hpt : (∑ i : Fin n, u z i * yHess (pseudoSphericalH n γ) z (u z) w i) =
        ∑ i : Fin n, ((C * Sz⁻¹ * Dw) * (u z i) ^ (1 + γ) - C * ((u z i) ^ γ * w i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [yHess_pseudoSphericalH_apply hγ z (hu z) w i]
      have hui : 0 < u z i := hu z i
      have hsub1 : (u z i) ^ (γ - 1) * u z i = (u z i) ^ γ := by
        rw [Real.rpow_sub hui, Real.rpow_one, div_mul_cancel₀ _ hui.ne']
      have hadd1 : u z i * (u z i) ^ γ = (u z i) ^ (1 + γ) := by
        rw [add_comm (1 : ℝ) γ, Real.rpow_add hui, Real.rpow_one, mul_comm]
      dsimp only [C, Sz, Dw]
      calc u z i * ((1 / (n : ℝ)) * (∑ j : Fin n, (u z j) ^ (1 + γ)) ^ (-(γ / (1 + γ))) *
              ((∑ j : Fin n, (u z j) ^ (1 + γ))⁻¹ * (∑ j : Fin n, (u z j) ^ γ * w j) *
                (u z i) ^ γ - (u z i) ^ (γ - 1) * w i))
          = (1 / (n : ℝ)) * (∑ j : Fin n, (u z j) ^ (1 + γ)) ^ (-(γ / (1 + γ))) *
              (∑ j : Fin n, (u z j) ^ (1 + γ))⁻¹ * (∑ j : Fin n, (u z j) ^ γ * w j) *
              (u z i * (u z i) ^ γ) -
            (1 / (n : ℝ)) * (∑ j : Fin n, (u z j) ^ (1 + γ)) ^ (-(γ / (1 + γ))) *
              ((u z i) ^ (γ - 1) * u z i) * w i := by ring
        _ = (1 / (n : ℝ)) * (∑ j : Fin n, (u z j) ^ (1 + γ)) ^ (-(γ / (1 + γ))) *
              (∑ j : Fin n, (u z j) ^ (1 + γ))⁻¹ * (∑ j : Fin n, (u z j) ^ γ * w j) *
              (u z i) ^ (1 + γ) -
            (1 / (n : ℝ)) * (∑ j : Fin n, (u z j) ^ (1 + γ)) ^ (-(γ / (1 + γ))) *
              ((u z i) ^ γ * w i) := by rw [hadd1, hsub1]; ring
    have hSz_ne : Sz ≠ 0 := (sum_rpow_pos (1 + γ) (hu z) (e x)).ne'
    rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change (C * Sz⁻¹ * Dw) * Sz - C * Dw = 0
    field_simp [hSz_ne]; ring
  have hHessDf : ∀ z : X,
      yHess (pseudoSphericalH n γ) z (u z) (steinDiff (completeLocalL e) p θ f z) (e x) =
      (1 / (n : ℝ)) * ((p θ x) ^ γ / M ^ (γ / (1 + γ))) * (Nf / M - f x) := fun z ↦ by
    rw [yHess_pseudoSphericalH_apply hγ z (hu z) _ (e x), hSu z, hpow2 z]
    have hdot : (∑ j : Fin n, (u z j) ^ γ * steinDiff (completeLocalL e) p θ f z j) =
        (Nf - f z * M) / (p θ z) ^ (1 + γ) := by
      rw [← e.sum_comp]
      have hterm : ∀ v : X, (u z (e v)) ^ γ * steinDiff (completeLocalL e) p θ f z (e v) =
          (p θ v * f v * (p θ v) ^ γ - f z * (p θ v * (p θ v) ^ γ)) / (p θ z) ^ (1 + γ) := by
        intro v
        rw [steinDiff_def]
        simp only [u, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, completeLocalL_apply,
          e.symm_apply_apply]
        rw [← div_eq_inv_mul, Real.div_rpow (hp v).le (hp z).le]
        have hpz : p θ z ≠ 0 := (hp z).ne'
        have hpzγ : (p θ z) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (hp z) γ).ne'
        have hpz1γ : (p θ z) ^ (1 + γ) = p θ z * (p θ z) ^ γ := by
          rw [add_comm (1 : ℝ) γ, Real.rpow_add (hp z), Real.rpow_one, mul_comm]
        rw [hpz1γ]; field_simp [hpz, hpzγ]
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    have hcoord : (u z (e x)) ^ (γ - 1) * steinDiff (completeLocalL e) p θ f z (e x) =
        ((p θ x) ^ γ / (p θ z) ^ γ) * (f x - f z) := by
      have hux : 0 < u z (e x) := hu z (e x)
      have hdf : steinDiff (completeLocalL e) p θ f z (e x) = u z (e x) * (f x - f z) := by
        rw [steinDiff_def]
        simp only [u, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, completeLocalL_apply,
          e.symm_apply_apply]
        ring
      rw [hdf, ← mul_assoc, Real.rpow_sub hux, Real.rpow_one, div_mul_cancel₀ _ hux.ne']
      simp only [u, PiLp.smul_apply, smul_eq_mul, completeLocalL_apply, e.symm_apply_apply]
      rw [← div_eq_inv_mul, Real.div_rpow (hp x).le (hp z).le]
    have huxγ : (u z (e x)) ^ γ = (p θ x) ^ γ / (p θ z) ^ γ := by
      simp only [u, PiLp.smul_apply, smul_eq_mul, completeLocalL_apply, e.symm_apply_apply]
      rw [← div_eq_inv_mul, Real.div_rpow (hp x).le (hp z).le]
    rw [hdot, hcoord, huxγ]
    have hpz1γ : (p θ z) ^ (1 + γ) ≠ 0 := (Real.rpow_pos_of_pos (hp z) (1 + γ)).ne'
    have hpzγ : (p θ z) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (hp z) γ).ne'
    have hM0 : M ≠ 0 := hM_pos.ne'
    have hMγ : M ^ (γ / (1 + γ)) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
    field_simp [hpz1γ, hpzγ, hM0, hMγ]; ring
  have hcard : Fintype.card X = n := (Fintype.card_congr e).trans (Fintype.card_fin n)
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (e x).pos).ne'
  rw [steinOp_def, hInner0 x _, sub_zero, completeLocalLStar_apply]
  dsimp only [u] at hHessDf
  simp_rw [hHessDf]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  dsimp only [Nf, M]
  field_simp [hn0]

/-- Expectation form of `pseudoSpherical_steinOp_eq` matching the display in Section 6.2. -/
theorem pseudoSpherical_steinOp_eq_densityExpect {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {n d : ℕ} (e : X ≃ Fin n) {γ : ℝ} (hγ : 0 < γ)
    {p : EuclideanSpace ℝ (Fin d) → X → ℝ} {θ : EuclideanSpace ℝ (Fin d)}
    (hp : ∀ z, 0 < p θ z) (f : X → ℝ) (x : X) :
    steinOp (completeLocalL e) (completeLocalLStar e) (pseudoSphericalH n γ) p θ f x =
      ((p θ x) ^ γ /
          (densityExpect Measure.count (p θ) (fun z ↦ (p θ z) ^ γ)) ^ (γ / (1 + γ))) *
        (densityExpect Measure.count (p θ) (fun z ↦ f z * (p θ z) ^ γ) /
          densityExpect Measure.count (p θ) (fun z ↦ (p θ z) ^ γ) - f x) := by
  rw [pseudoSpherical_steinOp_eq e hγ hp f x]
  simp only [densityExpect_def, integral_count_eq_sum, mul_assoc]

end PseudoSphericalExample

end Papers.arxiv_2610_29510

end
