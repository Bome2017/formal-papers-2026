module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiseok Chae, Donghwan Kim, "Understanding
   Schedule-Free Methods in Nonconvex Optimization: Rate Guarantees and Escaping Saddles",
   arXiv:2607.09167 (v1), https://arxiv.org/abs/2607.09167. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2607_09167.Defs
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Bases
import TauCeti.Analysis.Calculus.Gradient

/-!
# Nonautonomous Dynamical System Formulation and Jacobian Invertibility of `SF-GD`

Formalization of strict saddle fixed points, the local diffeomorphism pushforward lemma
(`lemmata_bag.tex`, Appendix A.2), and differentiability and Jacobian determinant invertibility of
the `SF-GD` transition map `h_k` (`appx.tex`, Appendix G) from Chae and Kim (`arXiv:2607.09167v1`),
proved in Lean under standard Lean axioms.

## Main declarations

* Strict saddles and fixed points: `IsStrictSaddle`, `isStrictSaddle_def`, `isStrictSaddle_iff`,
  `strictSaddleFixedSet`, `strictSaddleFixedSet_def`, `mem_strictSaddleFixedSet`,
  `sfgdNonautoMap_fixed_of_gradient_eq_zero`, `sfgdNonautoMap_fixed_iff`, and
  `strictSaddleFixedSet_subset_fixedPoints`.
* Local diffeomorphism pushforward: `absolutelyContinuous_map_of_contDiff_bijective_fderiv_haar`,
  `absolutelyContinuous_map_of_contDiff_bijective_fderiv`, and
  `absolutelyContinuous_map_of_det_fderiv_ne_zero`.
* Differentiability, Jacobian determinant, and invertibility of `Dh_k`: `ProdLp2`,
  `sfgdNonautoMapLp`, `prodLp2EuclideanEquiv`, `sfgdNonautoMapEuc`, `sfgdNonautoMapLpDeriv`,
  `hasFDerivAt_sfgdNonautoMapLp`, `fderiv_sfgdNonautoMapLp`, `contDiff_sfgdNonautoMapLp`,
  `contDiff_sfgdNonautoMapEuc`, `det_fderiv_sfgdNonautoMapLp_finrank`,
  `det_fderiv_sfgdNonautoMapLp`, `norm_hessianOperator_le_of_contDiff`,
  `bijective_fderiv_sfgdNonautoMapLp`, and `bijective_fderiv_sfgdNonautoMapEuc`.

## Source correspondence

From `main.tex`, `lemmata_bag.tex`, and `appx.tex`:
* `\Cref{prop:fixed-points}` (`\eqref{eqn:mv-system}`, `\eqref{eqn:ul-decomposition}`):
  `sfgdNonautoMap_fixed_iff`.
* `\eqref{eqn:fixed-pts}`: `IsStrictSaddle`, `strictSaddleFixedSet`.
* `\Cref{lem:diffeo}` (`\eqref{eqn:lambda-null}`):
  `absolutelyContinuous_map_of_contDiff_bijective_fderiv`,
  `absolutelyContinuous_map_of_det_fderiv_ne_zero`.
* `\Cref{prop:hk-diff}` (`\eqref{eqn:det-dhk}`): `det_fderiv_sfgdNonautoMapLp`,
  `bijective_fderiv_sfgdNonautoMapLp`, `bijective_fderiv_sfgdNonautoMapEuc`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2607_09167

private lemma withLp_prod_ext {E : Type*} {p q : WithLp 2 (E × E)}
    (h1 : p.ofLp.1 = q.ofLp.1) (h2 : p.ofLp.2 = q.ofLp.2) : p = q :=
  (WithLp.equiv 2 (E × E)).injective (Prod.ext h1 h2)

private lemma withLp_prod_norm_sq {E : Type*} [NormedAddCommGroup E] (p : WithLp 2 (E × E)) :
    ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 p

/-! ### 1. Strict Saddle Points and Fixed Points of the `SF-GD` Transition Map -/

section FixedPoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A point `xStar` is a strict saddle point of `f` if `∇f(xStar) = 0` and the Hessian operator
`∇²f(xStar)` admits a unit direction of strictly negative curvature. -/
def IsStrictSaddle (f : E → ℝ) (xStar : E) : Prop :=
  gradient f xStar = 0 ∧ ∃ v : E, ‖v‖ = 1 ∧ ⟪TauCeti.hessianOperator f xStar v, v⟫ < 0

/-- Defining formula for `IsStrictSaddle`. -/
theorem isStrictSaddle_def (f : E → ℝ) (xStar : E) :
    IsStrictSaddle f xStar =
      (gradient f xStar = 0 ∧ ∃ v : E, ‖v‖ = 1 ∧ ⟪TauCeti.hessianOperator f xStar v, v⟫ < 0) :=
  rfl

/-- Characterization of `IsStrictSaddle`. -/
@[simp, grind =]
theorem isStrictSaddle_iff {f : E → ℝ} {xStar : E} :
    IsStrictSaddle f xStar ↔
      gradient f xStar = 0 ∧ ∃ v : E, ‖v‖ = 1 ∧ ⟪TauCeti.hessianOperator f xStar v, v⟫ < 0 :=
  Iff.rfl

/-- Stationarity from `IsStrictSaddle`. -/
theorem IsStrictSaddle.gradient_eq_zero {f : E → ℝ} {xStar : E} (h : IsStrictSaddle f xStar) :
    gradient f xStar = 0 := h.1

/-- Negative curvature direction from `IsStrictSaddle`. -/
theorem IsStrictSaddle.exists_neg_curvature {f : E → ℝ} {xStar : E} (h : IsStrictSaddle f xStar) :
    ∃ v : E, ‖v‖ = 1 ∧ ⟪TauCeti.hessianOperator f xStar v, v⟫ < 0 := h.2

/-- The diagonal set `{(x*, x*) : x* is a strict saddle point of f}` of strict-saddle fixed
points of the two-sequence `SF-GD` dynamical system. -/
def strictSaddleFixedSet (f : E → ℝ) : Set (E × E) :=
  {p | p.1 = p.2 ∧ IsStrictSaddle f p.2}

/-- Defining formula for `strictSaddleFixedSet`. -/
theorem strictSaddleFixedSet_def (f : E → ℝ) :
    strictSaddleFixedSet f = {p | p.1 = p.2 ∧ IsStrictSaddle f p.2} := rfl

/-- Membership characterization for `strictSaddleFixedSet`. -/
@[simp, grind =]
theorem mem_strictSaddleFixedSet {f : E → ℝ} {p : E × E} :
    p ∈ strictSaddleFixedSet f ↔ p.1 = p.2 ∧ IsStrictSaddle f p.2 := Iff.rfl

/-- Every stationary point `xStar` yields a common fixed point `(xStar, xStar)` of
`sfgdNonautoMap f β γ c k` for all `β`, `γ`, `c`, and `k`. -/
theorem sfgdNonautoMap_fixed_of_gradient_eq_zero (f : E → ℝ) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ)
    {xStar : E} (hgrad : gradient f xStar = 0) :
    sfgdNonautoMap f β γ c k (xStar, xStar) = (xStar, xStar) := by
  rw [sfgdNonautoMap_apply, sfTwoSeqStep_apply]; simp [hgrad]

/-- Every point in `strictSaddleFixedSet f` is a common fixed point of
`sfgdNonautoMap f β γ c k`. -/
theorem strictSaddleFixedSet_subset_fixedPoints (f : E → ℝ) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ)
    {p : E × E} (hp : p ∈ strictSaddleFixedSet f) :
    sfgdNonautoMap f β γ c k p = p := by
  rcases p with ⟨yStar, xStar⟩
  rcases hp with ⟨hyx, hs⟩
  dsimp only at hyx hs; rw [hyx]
  exact sfgdNonautoMap_fixed_of_gradient_eq_zero f β γ c k hs.gradient_eq_zero

/-- Characterization of fixed points of `sfgdNonautoMap f β γ c k`: when `β ≠ 1`, `γ k ≠ 0`, and
`c k ≠ 0`, `(yStar, xStar)` is fixed by `sfgdNonautoMap f β γ c k` if and only if `yStar = xStar`
and `∇f(xStar) = 0`. -/
theorem sfgdNonautoMap_fixed_iff {β : ℝ} (hβ : β ≠ 1) {γ c : ℕ → ℝ} {k : ℕ}
    (hγ : γ k ≠ 0) (hc : c k ≠ 0) (f : E → ℝ) (yStar xStar : E) :
    sfgdNonautoMap f β γ c k (yStar, xStar) = (yStar, xStar) ↔
      yStar = xStar ∧ gradient f xStar = 0 := by
  constructor
  · intro hfix
    rw [sfgdNonautoMap_apply, sfTwoSeqStep_apply, Prod.mk.injEq] at hfix
    rcases hfix with ⟨h1, h2⟩
    have h1' : (β * c k / (1 - β)) • (yStar - xStar) -
        (γ k * (1 - β + β * c k)) • gradient f yStar = 0 := by
      have hsub := congrArg (fun u ↦ u - yStar) h1
      dsimp only at hsub; rw [sub_self] at hsub; convert hsub using 1; abel
    have h2' : (c k / (1 - β)) • (yStar - xStar) - (γ k * c k) • gradient f yStar = 0 := by
      have hsub := congrArg (fun u ↦ u - xStar) h2
      dsimp only at hsub; rw [sub_self] at hsub; convert hsub using 1; abel
    have hcomb : -((γ k * (1 - β)) • gradient f yStar) = 0 := by
      calc -((γ k * (1 - β)) • gradient f yStar)
          = ((β * c k / (1 - β)) • (yStar - xStar) -
              (γ k * (1 - β + β * c k)) • gradient f yStar) -
            β • ((c k / (1 - β)) • (yStar - xStar) - (γ k * c k) • gradient f yStar) := by
            simp only [div_eq_mul_inv]; module
        _ = 0 := by rw [h1', h2']; simp
    have h1β : 1 - β ≠ 0 := sub_ne_zero.2 hβ.symm
    have hgrad_y : gradient f yStar = 0 := by
      rw [neg_eq_zero, smul_eq_zero] at hcomb
      exact hcomb.resolve_left (mul_ne_zero hγ h1β)
    rw [hgrad_y, smul_zero, sub_zero, smul_eq_zero] at h2'
    have hyx : yStar = xStar := sub_eq_zero.1 (h2'.resolve_left (div_ne_zero hc h1β))
    exact ⟨hyx, hyx ▸ hgrad_y⟩
  · rintro ⟨rfl, hgrad⟩
    exact sfgdNonautoMap_fixed_of_gradient_eq_zero f β γ c k hgrad

end FixedPoints

/-! ### 2. Local Diffeomorphisms and Pushforward Absolute Continuity -/

section LocalDiffeo

/-- A `C¹` map on a finite-dimensional real normed space whose Fréchet derivative is bijective
everywhere preserves absolute continuity with respect to any additive Haar measure. -/
theorem absolutelyContinuous_map_of_contDiff_bijective_fderiv_haar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {vol μ : Measure E} [vol.IsAddHaarMeasure]
    (hμ : μ ≪ vol) {φ : E → E} (hφ : ContDiff ℝ 1 φ)
    (hbij : ∀ x : E, Function.Bijective (fderiv ℝ φ x)) :
    μ.map φ ≪ vol := by
  let f' : E → E ≃L[ℝ] E := fun x ↦
    (LinearEquiv.ofBijective (fderiv ℝ φ x).toLinearMap (hbij x)).toContinuousLinearEquiv
  have hf'_coe : ∀ x : E, (f' x : E →L[ℝ] E) = fderiv ℝ φ x := fun x ↦ by ext v; rfl
  have hf_strict : ∀ x : E, HasStrictFDerivAt φ (f' x : E →L[ℝ] E) x := fun x ↦ by
    rw [hf'_coe x]
    exact (hφ.contDiffAt (n := 1) (x := x)).hasStrictFDerivAt
      (hφ.differentiable one_ne_zero x).hasFDerivAt one_ne_zero
  let e : E → OpenPartialHomeomorph E E := fun x ↦ (hf_strict x).toOpenPartialHomeomorph φ
  obtain ⟨T, hT_count, hT_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : E ↦ (e x).source) (fun x ↦ (e x).open_source)
  have huniv : ⋃ x ∈ T, (e x).source = Set.univ := by
    rw [hT_eq]; ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨y, (hf_strict y).mem_toOpenPartialHomeomorph_source⟩
  have hsymm_diff : ∀ x : E, DifferentiableOn ℝ (e x).symm (e x).target := fun x y hy ↦
    ((e x).hasStrictFDerivAt_symm hy
      (hf_strict ((e x).symm y))).differentiableAt.differentiableWithinAt
  have hpre_null : ∀ S : Set E, vol S = 0 → vol (φ ⁻¹' S) = 0 := by
    intro S hvolS
    have hpre_eq : φ ⁻¹' S = ⋃ x ∈ T, (φ ⁻¹' S ∩ (e x).source) := by
      ext z; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun hz ↦ ?_, fun ⟨x, _, hz, _⟩ ↦ hz⟩
      have hz_u : z ∈ ⋃ x ∈ T, (e x).source := by rw [huniv]; trivial
      rcases Set.mem_iUnion₂.1 hz_u with ⟨x, hx, hzx⟩
      exact ⟨x, hx, hz, hzx⟩
    rw [hpre_eq, measure_biUnion_null_iff hT_count]
    intro x _
    have hsub : φ ⁻¹' S ∩ (e x).source ⊆ (e x).symm '' (S ∩ (e x).target) := by
      rintro z ⟨hzS, hz_src⟩
      exact ⟨φ z, ⟨hzS, (e x).map_source hz_src⟩, (e x).left_inv hz_src⟩
    exact measure_mono_null hsub
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero vol
        ((hsymm_diff x).mono Set.inter_subset_right)
        (measure_mono_null Set.inter_subset_left hvolS))
  intro S hvolS
  let S' := toMeasurable vol S
  have hle : (μ.map φ) S ≤ (μ.map φ) S' := measure_mono (subset_toMeasurable vol S)
  rw [Measure.map_apply hφ.continuous.measurable (measurableSet_toMeasurable vol S)] at hle
  exact nonpos_iff_eq_zero.1
    (hle.trans_eq (hμ (hpre_null S' ((measure_toMeasurable S).trans hvolS))))

/-- Local diffeomorphism pushforward lemma on `EuclideanSpace ℝ (Fin m)`: if `μ ≪ volume` and
`φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)` is `C¹` with bijective Fréchet
derivative everywhere, then `μ.map φ ≪ volume`. -/
theorem absolutelyContinuous_map_of_contDiff_bijective_fderiv {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : μ ≪ volume)
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hφ : ContDiff ℝ 1 φ)
    (hbij : ∀ x : EuclideanSpace ℝ (Fin m), Function.Bijective (fderiv ℝ φ x)) :
    μ.map φ ≪ volume :=
  absolutelyContinuous_map_of_contDiff_bijective_fderiv_haar hμ hφ hbij

/-- Determinant form of the local diffeomorphism pushforward lemma on `EuclideanSpace ℝ (Fin m)`:
if `μ ≪ volume` and `φ` is `C¹` with `det Dφ(x) ≠ 0` everywhere, then `μ.map φ ≪ volume`. -/
theorem absolutelyContinuous_map_of_det_fderiv_ne_zero {m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : μ ≪ volume)
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} (hφ : ContDiff ℝ 1 φ)
    (hdet : ∀ x : EuclideanSpace ℝ (Fin m), LinearMap.det (fderiv ℝ φ x).toLinearMap ≠ 0) :
    μ.map φ ≪ volume := by
  refine absolutelyContinuous_map_of_contDiff_bijective_fderiv hμ hφ fun x ↦ ?_
  have heq : (fderiv ℝ φ x : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =
      LinearMap.equivOfDetNeZero (fderiv ℝ φ x).toLinearMap (hdet x) := by ext v; rfl
  rw [heq]
  exact (LinearMap.equivOfDetNeZero (fderiv ℝ φ x).toLinearMap (hdet x)).bijective

end LocalDiffeo

/-! ### 3. Differentiability, Jacobian Determinant, and Invertibility of `Dh_k` -/

section JacobianAndInvertibility

/-- `L²` product inner product space `WithLp 2 (E × E)` used as the phase space of `(y_k, x_k)`. -/
abbrev ProdLp2 (E : Type _) := WithLp 2 (E × E)

/-- Nonautonomous `SF-GD` transition map lifted to `WithLp 2 (E × E)`. -/
def sfgdNonautoMapLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) (p : WithLp 2 (E × E)) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (sfgdNonautoMap f β γ c k p.ofLp)

/-- Defining formula for `sfgdNonautoMapLp`. -/
theorem sfgdNonautoMapLp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) (p : WithLp 2 (E × E)) :
    sfgdNonautoMapLp f β γ c k p = WithLp.toLp 2 (sfgdNonautoMap f β γ c k p.ofLp) := rfl

/-- Unfolding lemma for `sfgdNonautoMapLp`. -/
@[simp, grind =]
theorem sfgdNonautoMapLp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) (p : WithLp 2 (E × E)) :
    sfgdNonautoMapLp f β γ c k p = WithLp.toLp 2 (sfgdNonautoMap f β γ c k p.ofLp) := rfl

private lemma fin_addCases_castAdd {d : ℕ} (u v : Fin d → ℝ) (j : Fin d) :
    Fin.addCases u v (Fin.castAdd d j) = u j := by
  simp [Fin.addCases]

private lemma fin_addCases_natAdd {d : ℕ} (u v : Fin d → ℝ) (j : Fin d) :
    Fin.addCases u v (Fin.natAdd d j) = v j := by
  simp [Fin.addCases]

/-- Canonical linear isometric equivalence identifying `WithLp 2 (ℝ^d × ℝ^d)` with `ℝ^{d + d}`
via `Fin.addCases`. -/
def prodLp2EuclideanEquiv (d : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (d + d)) where
  toFun p := WithLp.toLp 2 (Fin.addCases p.ofLp.1.ofLp p.ofLp.2.ofLp)
  invFun q := WithLp.toLp 2
    (WithLp.toLp 2 (fun j : Fin d ↦ q.ofLp (Fin.castAdd d j)),
     WithLp.toLp 2 (fun j : Fin d ↦ q.ofLp (Fin.natAdd d j)))
  left_inv p := by
    apply withLp_prod_ext <;> ext j <;> simp [Fin.addCases]
  right_inv q := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · exact fin_addCases_castAdd _ _ j
    · exact fin_addCases_natAdd _ _ j
  map_add' p₁ p₂ := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [Fin.addCases]
  map_smul' r p := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [Fin.addCases]
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), withLp_prod_norm_sq,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
    simp [Fin.addCases]

/-- Forward application formula for `prodLp2EuclideanEquiv`. -/
@[simp]
theorem prodLp2EuclideanEquiv_apply (d : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    prodLp2EuclideanEquiv d p = WithLp.toLp 2 (Fin.addCases p.ofLp.1.ofLp p.ofLp.2.ofLp) := rfl

/-- Inverse application formula for `prodLp2EuclideanEquiv`. -/
@[simp]
theorem prodLp2EuclideanEquiv_symm_apply (d : ℕ) (q : EuclideanSpace ℝ (Fin (d + d))) :
    (prodLp2EuclideanEquiv d).symm q =
      WithLp.toLp 2
        (WithLp.toLp 2 (fun j : Fin d ↦ q.ofLp (Fin.castAdd d j)),
         WithLp.toLp 2 (fun j : Fin d ↦ q.ofLp (Fin.natAdd d j))) := rfl

/-- The canonical identification `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
EuclideanSpace ℝ (Fin (d + d))` preserves Lebesgue measure. -/
theorem measurePreserving_prodLp2EuclideanEquiv_toLp (d : ℕ) :
    MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        prodLp2EuclideanEquiv d (WithLp.toLp 2 p))
      (volume.prod volume) volume :=
  (LinearIsometryEquiv.measurePreserving (prodLp2EuclideanEquiv d)).comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))

/-- Nonautonomous `SF-GD` transition map conjugated onto `EuclideanSpace ℝ (Fin (d + d))`. -/
def sfgdNonautoMapEuc {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin (d + d)) → EuclideanSpace ℝ (Fin (d + d)) :=
  prodLp2EuclideanEquiv d ∘ sfgdNonautoMapLp f β γ c k ∘ (prodLp2EuclideanEquiv d).symm

/-- Defining formula for `sfgdNonautoMapEuc`. -/
theorem sfgdNonautoMapEuc_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (γ c : ℕ → ℝ)
    (k : ℕ) :
    sfgdNonautoMapEuc f β γ c k =
      prodLp2EuclideanEquiv d ∘ sfgdNonautoMapLp f β γ c k ∘ (prodLp2EuclideanEquiv d).symm := rfl

/-- Unfolding lemma for `sfgdNonautoMapEuc`. -/
@[simp, grind =]
theorem sfgdNonautoMapEuc_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (γ c : ℕ → ℝ)
    (k : ℕ) (q : EuclideanSpace ℝ (Fin (d + d))) :
    sfgdNonautoMapEuc f β γ c k q =
      prodLp2EuclideanEquiv d (sfgdNonautoMapLp f β γ c k ((prodLp2EuclideanEquiv d).symm q)) := rfl

section DerivAndDet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private def withLpFstL : WithLp 2 (E × E) →L[ℝ] E :=
  LinearMap.mkContinuous
    ((LinearMap.fst ℝ E E).comp (WithLp.linearEquiv 2 ℝ (E × E)).toLinearMap)
    1 (fun p ↦ by
      change ‖p.ofLp.1‖ ≤ 1 * ‖p‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), withLp_prod_norm_sq]
      linarith [sq_nonneg ‖p.ofLp.2‖])

private def withLpSndL : WithLp 2 (E × E) →L[ℝ] E :=
  LinearMap.mkContinuous
    ((LinearMap.snd ℝ E E).comp (WithLp.linearEquiv 2 ℝ (E × E)).toLinearMap)
    1 (fun p ↦ by
      change ‖p.ofLp.2‖ ≤ 1 * ‖p‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), withLp_prod_norm_sq]
      linarith [sq_nonneg ‖p.ofLp.1‖])

private def withLpMkL : (E × E) →L[ℝ] WithLp 2 (E × E) :=
  LinearMap.mkContinuous
    (WithLp.linearEquiv 2 ℝ (E × E)).symm.toLinearMap
    2 (fun q ↦ by
      change ‖WithLp.toLp 2 q‖ ≤ 2 * ‖q‖
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), withLp_prod_norm_sq]
      have h1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
      have h2 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
      nlinarith [norm_nonneg q.1, norm_nonneg q.2, norm_nonneg q])

/-- Explicit continuous linear map representing the Fréchet derivative `Dh_k(p)` of
`sfgdNonautoMapLp f β γ c k` at `p : WithLp 2 (E × E)`. -/
def sfgdNonautoMapLpDeriv (f : E → ℝ) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) (p : WithLp 2 (E × E)) :
    WithLp 2 (E × E) →L[ℝ] WithLp 2 (E × E) :=
  let fstL : WithLp 2 (E × E) →L[ℝ] E :=
    LinearMap.mkContinuous
      ((LinearMap.fst ℝ E E).comp (WithLp.linearEquiv 2 ℝ (E × E)).toLinearMap)
      1 (fun q ↦ by
        change ‖q.fst‖ ≤ 1 * ‖q‖
        rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        linarith [sq_nonneg ‖q.snd‖])
  let sndL : WithLp 2 (E × E) →L[ℝ] E :=
    LinearMap.mkContinuous
      ((LinearMap.snd ℝ E E).comp (WithLp.linearEquiv 2 ℝ (E × E)).toLinearMap)
      1 (fun q ↦ by
        change ‖q.snd‖ ≤ 1 * ‖q‖
        rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        linarith [sq_nonneg ‖q.fst‖])
  let mkL : (E × E) →L[ℝ] WithLp 2 (E × E) :=
    LinearMap.mkContinuous
      (WithLp.linearEquiv 2 ℝ (E × E)).symm.toLinearMap
      2 (fun q ↦ by
        change ‖WithLp.toLp 2 q‖ ≤ 2 * ‖q‖
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.toLp_fst, WithLp.toLp_snd]
        have h1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
        have h2 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
        nlinarith [norm_nonneg q.1, norm_nonneg q.2, norm_nonneg q])
  let H : E →L[ℝ] E := TauCeti.hessianOperator f p.ofLp.1
  let d1 : WithLp 2 (E × E) →L[ℝ] E :=
    fstL + (β * c k / (1 - β)) • (fstL - sndL) -
      (γ k * (1 - β + β * c k)) • (H ∘L fstL)
  let d2 : WithLp 2 (E × E) →L[ℝ] E :=
    sndL + (c k / (1 - β)) • (fstL - sndL) -
      (γ k * c k) • (H ∘L fstL)
  mkL ∘L (d1.prod d2)

/-- Application formula for `sfgdNonautoMapLpDeriv`. -/
theorem sfgdNonautoMapLpDeriv_apply (f : E → ℝ) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ)
    (p dp : WithLp 2 (E × E)) :
    sfgdNonautoMapLpDeriv f β γ c k p dp =
      WithLp.toLp 2
        (dp.ofLp.1 + (β * c k / (1 - β)) • (dp.ofLp.1 - dp.ofLp.2) -
          (γ k * (1 - β + β * c k)) • TauCeti.hessianOperator f p.ofLp.1 dp.ofLp.1,
         dp.ofLp.2 + (c k / (1 - β)) • (dp.ofLp.1 - dp.ofLp.2) -
          (γ k * c k) • TauCeti.hessianOperator f p.ofLp.1 dp.ofLp.1) := rfl

/-- Fréchet differentiability of `sfgdNonautoMapLp f β γ c k` when `f` is `C²`. -/
theorem hasFDerivAt_sfgdNonautoMapLp {f : E → ℝ} (hf2 : ContDiff ℝ 2 f) (β : ℝ)
    (γ c : ℕ → ℝ) (k : ℕ) (p : WithLp 2 (E × E)) :
    HasFDerivAt (sfgdNonautoMapLp f β γ c k) (sfgdNonautoMapLpDeriv f β γ c k p) p := by
  have hfst : HasFDerivAt (fun q : WithLp 2 (E × E) ↦ q.ofLp.1) withLpFstL p :=
    withLpFstL.hasFDerivAt
  have hsnd : HasFDerivAt (fun q : WithLp 2 (E × E) ↦ q.ofLp.2) withLpSndL p :=
    withLpSndL.hasFDerivAt
  have hgrad_at : HasFDerivAt (gradient f) (TauCeti.hessianOperator f p.ofLp.1) p.ofLp.1 :=
    (hf2.contDiffAt (n := 2) (x := p.ofLp.1)).hasFDerivAt_gradient
  have hgrad_y : HasFDerivAt (fun q : WithLp 2 (E × E) ↦ gradient f q.ofLp.1)
      (TauCeti.hessianOperator f p.ofLp.1 ∘L withLpFstL) p :=
    HasFDerivAt.comp (g := gradient f) p hgrad_at hfst
  have hd1 := (hfst.add ((hfst.sub hsnd).const_smul (β * c k / (1 - β)))).sub
    (hgrad_y.const_smul (γ k * (1 - β + β * c k)))
  have hd2 := (hsnd.add ((hfst.sub hsnd).const_smul (c k / (1 - β)))).sub
    (hgrad_y.const_smul (γ k * c k))
  exact withLpMkL.hasFDerivAt.comp p (hd1.prodMk hd2)

/-- Explicit `fderiv` formula for `sfgdNonautoMapLp f β γ c k`. -/
theorem fderiv_sfgdNonautoMapLp {f : E → ℝ} (hf2 : ContDiff ℝ 2 f) (β : ℝ)
    (γ c : ℕ → ℝ) (k : ℕ) (p : WithLp 2 (E × E)) :
    fderiv ℝ (sfgdNonautoMapLp f β γ c k) p = sfgdNonautoMapLpDeriv f β γ c k p :=
  (hasFDerivAt_sfgdNonautoMapLp hf2 β γ c k p).fderiv

/-- Continuous differentiability (`C¹`) of `sfgdNonautoMapLp f β γ c k` when `f` is `C²`. -/
theorem contDiff_sfgdNonautoMapLp {f : E → ℝ} (hf2 : ContDiff ℝ 2 f) (β : ℝ)
    (γ c : ℕ → ℝ) (k : ℕ) :
    ContDiff ℝ 1 (sfgdNonautoMapLp f β γ c k) := by
  have hfst : ContDiff ℝ 1 (withLpFstL : WithLp 2 (E × E) →L[ℝ] E) :=
    (withLpFstL : WithLp 2 (E × E) →L[ℝ] E).contDiff
  have hsnd : ContDiff ℝ 1 (withLpSndL : WithLp 2 (E × E) →L[ℝ] E) :=
    (withLpSndL : WithLp 2 (E × E) →L[ℝ] E).contDiff
  have hgrad : ContDiff ℝ 1 (fun q : WithLp 2 (E × E) ↦ gradient f (withLpFstL q)) :=
    (hf2.gradient_right (m := 1) le_rfl).comp hfst
  have hc1 := (hfst.add ((contDiff_const (c := β * c k / (1 - β))).smul (hfst.sub hsnd))).sub
    ((contDiff_const (c := γ k * (1 - β + β * c k))).smul hgrad)
  have hc2 := (hsnd.add ((contDiff_const (c := c k / (1 - β))).smul (hfst.sub hsnd))).sub
    ((contDiff_const (c := γ k * c k)).smul hgrad)
  exact (withLpMkL : (E × E) →L[ℝ] WithLp 2 (E × E)).contDiff.comp (hc1.prodMk hc2)

/-- Continuous differentiability (`C¹`) of `sfgdNonautoMapEuc f β γ c k` when `f` is `C²`. -/
theorem contDiff_sfgdNonautoMapEuc {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf2 : ContDiff ℝ 2 f) (β : ℝ) (γ c : ℕ → ℝ) (k : ℕ) :
    ContDiff ℝ 1 (sfgdNonautoMapEuc f β γ c k) :=
  (prodLp2EuclideanEquiv d).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    ((contDiff_sfgdNonautoMapLp hf2 β γ c k).comp
      (prodLp2EuclideanEquiv d).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)

private def blockUpperLin {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A B D : V →ₗ[ℝ] V) : (V × V) →ₗ[ℝ] (V × V) where
  toFun p := (A p.1 + B p.2, D p.2)
  map_add' p q := by ext <;> simp [add_add_add_comm]
  map_smul' r p := by ext <;> simp [smul_add]

private def blockLowerLin {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A C D : V →ₗ[ℝ] V) : (V × V) →ₗ[ℝ] (V × V) where
  toFun p := (A p.1, C p.1 + D p.2)
  map_add' p q := by ext <;> simp [add_add_add_comm]
  map_smul' r p := by ext <;> simp [smul_add]

private lemma det_blockUpperLin {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A B D : V →ₗ[ℝ] V) :
    LinearMap.det (blockUpperLin A B D) = LinearMap.det A * LinearMap.det D := by
  classical
  let b := Module.Free.chooseBasis ℝ V
  have hmat : LinearMap.toMatrix (b.prod b) (b.prod b) (blockUpperLin A B D) =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) (LinearMap.toMatrix b b B)
        0 (LinearMap.toMatrix b b D) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix, blockUpperLin]
  rw [← LinearMap.det_toMatrix (b.prod b), hmat, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

private lemma det_blockLowerLin {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A C D : V →ₗ[ℝ] V) :
    LinearMap.det (blockLowerLin A C D) = LinearMap.det A * LinearMap.det D := by
  classical
  let b := Module.Free.chooseBasis ℝ V
  have hmat : LinearMap.toMatrix (b.prod b) (b.prod b) (blockLowerLin A C D) =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) 0
        (LinearMap.toMatrix b b C) (LinearMap.toMatrix b b D) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix, blockLowerLin]
  rw [← LinearMap.det_toMatrix (b.prod b), hmat, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

/-- Jacobian determinant identity for `Dh_k(p)` on any finite-dimensional real Hilbert space `E`
when `f` is `C²` and `β ≠ 1`:
`det Dh_k(p) = (1 - c_k)^{dim E} * det(I - γ_k (1 - β) ∇²f(y))`. -/
theorem det_fderiv_sfgdNonautoMapLp_finrank [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf2 : ContDiff ℝ 2 f) {β : ℝ} (hβ : β ≠ 1) (γ c : ℕ → ℝ) (k : ℕ)
    (p : WithLp 2 (E × E)) :
    LinearMap.det (fderiv ℝ (sfgdNonautoMapLp f β γ c k) p).toLinearMap =
      (1 - c k) ^ (Module.finrank ℝ E) *
        LinearMap.det
          (LinearMap.id - (γ k * (1 - β)) • (TauCeti.hessianOperator f p.ofLp.1).toLinearMap) := by
  rw [fderiv_sfgdNonautoMapLp hf2 β γ c k p]
  have h1β : 1 - β ≠ 0 := sub_ne_zero.2 hβ.symm
  let e := WithLp.linearEquiv 2 ℝ (E × E)
  let D : (E × E) →ₗ[ℝ] (E × E) :=
    e.toLinearMap ∘ₗ (sfgdNonautoMapLpDeriv f β γ c k p).toLinearMap ∘ₗ e.symm.toLinearMap
  have hdet_conj : LinearMap.det (sfgdNonautoMapLpDeriv f β γ c k p).toLinearMap =
      LinearMap.det D := by
    have hconj : (sfgdNonautoMapLpDeriv f β γ c k p).toLinearMap =
        e.symm.toLinearMap ∘ₗ D ∘ₗ e.toLinearMap := by ext q; simp [D]
    rw [hconj]; exact LinearMap.det_conj D e.symm
  let L₁ := blockUpperLin (V := E) LinearMap.id ((-β) • LinearMap.id) LinearMap.id
  let L₂ := blockLowerLin (V := E) LinearMap.id ((-(c k / (1 - β))) • LinearMap.id) LinearMap.id
  let H : E →ₗ[ℝ] E := (TauCeti.hessianOperator f p.ofLp.1).toLinearMap
  let U := blockUpperLin (LinearMap.id - (γ k * (1 - β)) • H) ((-β) • LinearMap.id)
    ((1 - c k) • LinearMap.id)
  have hcomp : L₂ ∘ₗ L₁ ∘ₗ D = U := by
    apply LinearMap.ext; rintro ⟨dy, dx⟩
    have hD : D (dy, dx) =
        (dy + (β * c k / (1 - β)) • (dy - dx) - (γ k * (1 - β + β * c k)) • H dy,
         dx + (c k / (1 - β)) • (dy - dx) - (γ k * c k) • H dy) := rfl
    apply Prod.ext
    · change (dy + (β * c k / (1 - β)) • (dy - dx) - (γ k * (1 - β + β * c k)) • H dy) +
          (-β) • (dx + (c k / (1 - β)) • (dy - dx) - (γ k * c k) • H dy) =
        dy - (γ k * (1 - β)) • H dy + (-β) • dx
      simp only [div_eq_mul_inv]
      module
    · simp only [LinearMap.comp_apply, LinearMap.coe_mk, hD, L₂, L₁, U, blockLowerLin,
        blockUpperLin, LinearMap.id_coe, id_eq, LinearMap.smul_apply, LinearMap.neg_apply,
        neg_smul, LinearMap.sub_apply]
      have hdx : 1 - c k =
          (1 - c k / (1 - β) + (c k / (1 - β)) * β) := by
        field_simp; ring
      have hH : (0 : ℝ) =
          (c k / (1 - β)) * (γ k * (1 - β + β * c k)) -
            (c k / (1 - β)) * (β * (γ k * c k)) - γ k * c k := by
        field_simp; ring
      calc
        -((c k / (1 - β)) •
            (dy + (β * c k / (1 - β)) • (dy - dx) - (γ k * (1 - β + β * c k)) • H dy +
              -(β • (dx + (c k / (1 - β)) • (dy - dx) - (γ k * c k) • H dy)))) +
            (dx + (c k / (1 - β)) • (dy - dx) - (γ k * c k) • H dy)
            = (1 - c k / (1 - β) + (c k / (1 - β)) * β) • dx +
                ((c k / (1 - β)) * (γ k * (1 - β + β * c k)) -
                  (c k / (1 - β)) * (β * (γ k * c k)) - γ k * c k) • H dy := by
              simp only [div_eq_mul_inv]; module
        _ = (1 - c k) • dx := by rw [← hdx, ← hH, zero_smul, add_zero]
  have hdet_L₁ : LinearMap.det L₁ = 1 := by simp [L₁, det_blockUpperLin, LinearMap.det_id]
  have hdet_L₂ : LinearMap.det L₂ = 1 := by simp [L₂, det_blockLowerLin, LinearMap.det_id]
  have hdet_U : LinearMap.det U =
      LinearMap.det (LinearMap.id - (γ k * (1 - β)) • H) * ((1 - c k) ^ (Module.finrank ℝ E)) := by
    rw [det_blockUpperLin, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hdet_eq := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp, LinearMap.det_comp, hdet_L₂, hdet_L₁, one_mul, one_mul] at hdet_eq
  rw [hdet_conj, hdet_eq, hdet_U, mul_comm]

/-- Jacobian determinant identity for `Dh_k(p)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem det_fderiv_sfgdNonautoMapLp {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf2 : ContDiff ℝ 2 f) {β : ℝ} (hβ : β ≠ 1) (γ c : ℕ → ℝ) (k : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    LinearMap.det (fderiv ℝ (sfgdNonautoMapLp f β γ c k) p).toLinearMap =
      (1 - c k) ^ d *
        LinearMap.det
          (LinearMap.id - (γ k * (1 - β)) • (TauCeti.hessianOperator f p.ofLp.1).toLinearMap) := by
  simpa only [finrank_euclideanSpace_fin] using
    det_fderiv_sfgdNonautoMapLp_finrank hf2 hβ γ c k p

/-- Operator norm bound `‖∇²f(x)‖ ≤ L` for a `C²` function with `L`-Lipschitz gradient. -/
theorem norm_hessianOperator_le_of_contDiff {f : E → ℝ} (hf2 : ContDiff ℝ 2 f)
    {L : ℝ} (hL : TauCeti.HasLipschitzGrad L f (gradient f)) (x : E) :
    ‖TauCeti.hessianOperator f x‖ ≤ L := by
  rw [← (hf2.contDiffAt (n := 2) (x := x)).hasFDerivAt_gradient.fderiv]
  exact norm_fderiv_le_of_lip' ℝ hL.1 (Eventually.of_forall fun y ↦ hL.2.2 y x)

/-- Invertibility of `Dh_k(p)` on `WithLp 2 (E × E)` when `f` is `C²` and `L`-smooth,
`β < 1`, `c_k < 1`, and `0 ≤ γ_k < 1 / ((1 - β) L)`. -/
theorem bijective_fderiv_sfgdNonautoMapLp [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf2 : ContDiff ℝ 2 f) {L : ℝ} (hL_pos : 0 < L)
    (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    {β : ℝ} (hβ₁ : β < 1) {γ c : ℕ → ℝ} {k : ℕ}
    (hc : c k < 1) (hγ₀ : 0 ≤ γ k) (hγ_ub : γ k < 1 / ((1 - β) * L))
    (p : WithLp 2 (E × E)) :
    Function.Bijective (fderiv ℝ (sfgdNonautoMapLp f β γ c k) p) := by
  have h1β : 0 < 1 - β := sub_pos.2 hβ₁
  let A : E →ₗ[ℝ] E :=
    LinearMap.id - (γ k * (1 - β)) • (TauCeti.hessianOperator f p.ofLp.1).toLinearMap
  have hA_inj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv; rw [LinearMap.mem_ker] at hv
    have hv_eq : v = (γ k * (1 - β)) • TauCeti.hessianOperator f p.ofLp.1 v := sub_eq_zero.1 hv
    by_contra hne
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hne
    have hcoeff_nn : 0 ≤ γ k * (1 - β) := mul_nonneg hγ₀ h1β.le
    have hH_le := norm_hessianOperator_le_of_contDiff hf2 hL p.ofLp.1
    have hmul_lt : γ k * (1 - β) * L < 1 := by
      have := (lt_div_iff₀ (mul_pos h1β hL_pos)).1 hγ_ub; linarith
    have hnorm_le : ‖v‖ ≤ (γ k * (1 - β) * L) * ‖v‖ := by
      calc ‖v‖ = ‖(γ k * (1 - β)) • TauCeti.hessianOperator f p.ofLp.1 v‖ := by
            conv_lhs => rw [hv_eq]
        _ = (γ k * (1 - β)) * ‖TauCeti.hessianOperator f p.ofLp.1 v‖ := by
            rw [norm_smul, Real.norm_of_nonneg hcoeff_nn]
        _ ≤ (γ k * (1 - β)) * (‖TauCeti.hessianOperator f p.ofLp.1‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hcoeff_nn
        _ ≤ (γ k * (1 - β)) * (L * ‖v‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH_le hv_pos.le) hcoeff_nn
        _ = (γ k * (1 - β) * L) * ‖v‖ := by ring
    linarith [mul_lt_mul_of_pos_right hmul_lt hv_pos]
  have hA_bij : Function.Bijective A := ⟨hA_inj, LinearMap.injective_iff_surjective.1 hA_inj⟩
  have hA_det : LinearMap.det A ≠ 0 := (LinearEquiv.ofBijective A hA_bij).isUnit_det'.ne_zero
  have hdet_ne : LinearMap.det (fderiv ℝ (sfgdNonautoMapLp f β γ c k) p).toLinearMap ≠ 0 := by
    rw [det_fderiv_sfgdNonautoMapLp_finrank hf2 hβ₁.ne γ c k p]
    exact mul_ne_zero (pow_ne_zero _ (sub_pos.2 hc).ne') hA_det
  have heq : (fderiv ℝ (sfgdNonautoMapLp f β γ c k) p : WithLp 2 (E × E) → WithLp 2 (E × E)) =
      LinearMap.equivOfDetNeZero (fderiv ℝ (sfgdNonautoMapLp f β γ c k) p).toLinearMap hdet_ne := by
    ext v; rfl
  rw [heq]
  exact (LinearMap.equivOfDetNeZero
    (fderiv ℝ (sfgdNonautoMapLp f β γ c k) p).toLinearMap hdet_ne).bijective

/-- Invertibility of `Dh_k(q)` on `EuclideanSpace ℝ (Fin (d + d))` under the same hypotheses. -/
theorem bijective_fderiv_sfgdNonautoMapEuc {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf2 : ContDiff ℝ 2 f) {L : ℝ} (hL_pos : 0 < L)
    (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    {β : ℝ} (hβ₁ : β < 1) {γ c : ℕ → ℝ} {k : ℕ}
    (hc : c k < 1) (hγ₀ : 0 ≤ γ k) (hγ_ub : γ k < 1 / ((1 - β) * L))
    (q : EuclideanSpace ℝ (Fin (d + d))) :
    Function.Bijective (fderiv ℝ (sfgdNonautoMapEuc f β γ c k) q) := by
  let e := (prodLp2EuclideanEquiv d).toContinuousLinearEquiv
  have hdiff_lp : DifferentiableAt ℝ (sfgdNonautoMapLp f β γ c k) (e.symm q) :=
    (hasFDerivAt_sfgdNonautoMapLp hf2 β γ c k (e.symm q)).differentiableAt
  have hfderiv : fderiv ℝ (sfgdNonautoMapEuc f β γ c k) q =
      e.toContinuousLinearMap ∘L
        (fderiv ℝ (sfgdNonautoMapLp f β γ c k) (e.symm q) ∘L e.symm.toContinuousLinearMap) := by
    have heq : sfgdNonautoMapEuc f β γ c k =
        fun x ↦ e (sfgdNonautoMapLp f β γ c k (e.symm x)) := rfl
    rw [heq]
    exact (e.hasFDerivAt.comp q (hdiff_lp.hasFDerivAt.comp q e.symm.hasFDerivAt)).fderiv
  rw [hfderiv]
  exact e.bijective.comp
    ((bijective_fderiv_sfgdNonautoMapLp hf2 hL_pos hL hβ₁ hc hγ₀ hγ_ub (e.symm q)).comp
      e.symm.bijective)

end DerivAndDet

end JacobianAndInvertibility

end Papers.arxiv_2607_09167

end
