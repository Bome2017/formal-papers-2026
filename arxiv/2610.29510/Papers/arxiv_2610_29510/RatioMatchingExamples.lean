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
public import Mathlib.Data.Fintype.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2610_29510.DirichletForm
public import Papers.arxiv_2610_29510.ScoringRule
public import Papers.arxiv_2610_29510.SteinOperator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Flip Operator and Ratio Matching on Binary Spin Configurations

Formalizes the coordinate-flip operator, ratio matching scoring rule, induced Stein operator,
Dirichlet form, `D`-kernel condition, and Stein-pair contraction criterion on `{±1}^p` from
Section 5.2 and Appendix C.2 of Nagai and Yano (2026), "A unified approach for estimation of
unnormalized models via Stein operators" (`arXiv:2610.29510v1`).

## Main declarations

- `Papers.arxiv_2610_29510.IsDiagHess`, `Papers.arxiv_2610_29510.posOrthant`,
  `Papers.arxiv_2610_29510.sumCoordH`: diagonal-Hessian predicate, positive orthant
  `(0, ∞)^m`, and separable coordinate-sum generators together with derivative, Hessian, and
  concavity API.
- `Papers.arxiv_2610_29510.spinVal`, `Papers.arxiv_2610_29510.flipCoord`,
  `Papers.arxiv_2610_29510.flipL`, `Papers.arxiv_2610_29510.flipLStar`,
  `Papers.arxiv_2610_29510.flip_isLinearOp`, `Papers.arxiv_2610_29510.flipLStar_isLinearOp`,
  `Papers.arxiv_2610_29510.flip_isAdjointPair`: coordinate-flip operator and its adjoint on
  `(Fin p → Bool, Measure.count)`.
- `Papers.arxiv_2610_29510.ratioMatchingH`, `Papers.arxiv_2610_29510.ratioMatchingW`,
  `Papers.arxiv_2610_29510.ratioMatching_scoringRule_eq`,
  `Papers.arxiv_2610_29510.ratioMatching_steinOp_eq`,
  `Papers.arxiv_2610_29510.ratioMatching_scoringDivergence_eq`,
  `Papers.arxiv_2610_29510.ratioMatching_dirichletForm_eq`: explicit scoring rule, Stein
  operator, divergence, and Dirichlet form formulas for ratio matching.
- `Papers.arxiv_2610_29510.hasDKernel_flip`,
  `Papers.arxiv_2610_29510.isSteinPair_flip_of_strictMono`: `D`-kernel property and
  Stein-pair contraction criterion for the coordinate-flip operator.

## Source correspondence

- `main.tex` (`arXiv:2610.29510v1`):
  - Section 5.2: `\eqref{eq:FlipOperator}`,
    `\eqref{eq:FlipOperatorAdjoint}`, ratio matching identities, and
    `\label{prp:SteinFormContractionRatioMatching}` (`isSteinPair_flip_of_strictMono`).
  - Appendix C.2: `\label{prp:DKernelFlip}`
    (`hasDKernel_flip`) and proof of `\label{prp:SteinFormContractionRatioMatching}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2610_29510

section Helpers

private lemma integrable_count_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) : Integrable f Measure.count :=
  Integrable.of_finite

private lemma integral_count_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ x, f x ∂Measure.count = ∑ x : α, f x := by
  rw [integral_fintype (integrable_count_finite f)]; simp

private lemma memLp_of_finite {α E : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure α) [IsFiniteMeasure μ] (f : α → E) :
    MemLp f 2 μ := by
  have := Fintype.ofFinite α
  exact MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ x : α, ‖f x‖)
    (Eventually.of_forall fun x ↦
      Finset.single_le_sum (fun z _ ↦ norm_nonneg (f z)) (Finset.mem_univ x))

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

/-- A generator `h` has a diagonal Hessian on `Y` if `(yHess h x y e_k)_j = 0` for `j ≠ k`. -/
def IsDiagHess {X : Type*} {m : ℕ} (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ x, ∀ y ∈ Y, ∀ j k : Fin m, j ≠ k → (yHess h x y (EuclideanSpace.single k 1)) j = 0

theorem isDiagHess_def {X : Type*} {m : ℕ} (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin m))) :
    IsDiagHess h Y ↔
      ∀ x, ∀ y ∈ Y, ∀ j k : Fin m, j ≠ k → (yHess h x y (EuclideanSpace.single k 1)) j = 0 :=
  Iff.rfl

theorem isDiagHess_iff_apply {X : Type*} {m : ℕ} (h : X → EuclideanSpace ℝ (Fin m) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin m))) :
    IsDiagHess h Y ↔
      ∀ x, ∀ y ∈ Y, ∀ (v : EuclideanSpace ℝ (Fin m)) (j : Fin m),
        (yHess h x y v) j = (yHess h x y (EuclideanSpace.single j 1)) j * v j := by
  refine ⟨fun hdiag x y hy v j ↦ ?_, fun happ x y hy j k hjk ↦ ?_⟩
  · have hv : v = ∑ k : Fin m, v k • EuclideanSpace.single k (1 : ℝ) := by
      ext i; rw [piLp_sum_apply]; simp [EuclideanSpace.single, PiLp.single_apply]
    nth_rw 1 [hv]; rw [map_sum, piLp_sum_apply, Finset.sum_eq_single j]
    · simp only [map_smul, PiLp.smul_apply, smul_eq_mul]; ring
    · intro k _ hkj; simp [map_smul, hdiag x y hy j k hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [happ x y hy (EuclideanSpace.single k 1) j]; simp [EuclideanSpace.single, hjk.symm]

/-- Positive orthant `Y = (0, ∞)^m` on `EuclideanSpace ℝ (Fin m)`. -/
def posOrthant (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {y | ∀ j : Fin m, 0 < y j}

@[simp] theorem mem_posOrthant {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    y ∈ posOrthant m ↔ ∀ j : Fin m, 0 < y j := Iff.rfl

theorem isOpen_posOrthant (m : ℕ) : IsOpen (posOrthant m) := by
  rw [show posOrthant m = ⋂ j : Fin m, (fun y : EuclideanSpace ℝ (Fin m) ↦ y j) ⁻¹'
      Set.Ioi 0 by ext y; simp]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (EuclideanSpace.proj j).continuous

theorem convex_posOrthant (m : ℕ) : Convex ℝ (posOrthant m) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab j
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases ha0 : a = 0
  · subst ha0; simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy₂ j
  · linarith [mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (hy₁ j), mul_nonneg hb (hy₂ j).le]

/-- Separable coordinate-sum generator `h(x, y) = ∑_{j=1}^m φ(y_j)`. -/
def sumCoordH {X : Type*} {m : ℕ} (φ : ℝ → ℝ) (_ : X) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ j : Fin m, φ (y j)

theorem sumCoordH_def {X : Type*} {m : ℕ} (φ : ℝ → ℝ) (x : X)
    (y : EuclideanSpace ℝ (Fin m)) : sumCoordH φ x y = ∑ j : Fin m, φ (y j) := rfl

private lemma hasFDerivAt_sumCoord {m : ℕ} {φ φ' : ℝ → ℝ}
    (hφ : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ' t) t)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ posOrthant m) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, φ (w j))
      (∑ j : Fin m, φ' (y j) • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
  convert HasFDerivAt.sum (u := Finset.univ)
    (fun j _ ↦ (hφ (y j) (hy j)).comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt)
  simp

/-- Differentiability on the positive orthant for separable coordinate-sum generators. -/
theorem differentiableAt_of_sumCoord {X : Type*} {m : ℕ}
    (H : X → EuclideanSpace ℝ (Fin m) → ℝ) {φ φ' : ℝ → ℝ}
    (hH : ∀ x, ∀ y ∈ posOrthant m, H x y = ∑ j : Fin m, φ (y j))
    (hφ : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ' t) t)
    (x : X) {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ posOrthant m) :
    DifferentiableAt ℝ (H x) y :=
  (hasFDerivAt_sumCoord hφ hy).differentiableAt.congr_of_eventuallyEq
    (eventually_of_mem ((isOpen_posOrthant m).mem_nhds hy) fun w hw ↦ hH x w hw)

/-- Gradient on the positive orthant for separable coordinate-sum generators. -/
theorem yGrad_of_sumCoord {X : Type*} {m : ℕ}
    (H : X → EuclideanSpace ℝ (Fin m) → ℝ) {φ φ' : ℝ → ℝ}
    (hH : ∀ x, ∀ y ∈ posOrthant m, H x y = ∑ j : Fin m, φ (y j))
    (hφ : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ' t) t)
    (x : X) {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ posOrthant m) :
    yGrad H x y = (WithLp.equiv 2 (Fin m → ℝ)).symm fun j ↦ φ' (y j) := by
  let g : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm fun j ↦ φ' (y j)
  have hgrad0 : HasGradientAt (fun w : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, φ (w j)) g y := by
    rw [hasGradientAt_iff_hasFDerivAt]; convert hasFDerivAt_sumCoord hφ hy using 1
    ext v; simp [g, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  exact (hgrad0.congr_of_eventuallyEq
    (eventually_of_mem ((isOpen_posOrthant m).mem_nhds hy) fun w hw ↦ hH x w hw)).gradient

/-- Coordinatewise Hessian action on the positive orthant for separable generators. -/
theorem yHess_apply_of_sumCoord {X : Type*} {m : ℕ}
    (H : X → EuclideanSpace ℝ (Fin m) → ℝ) {φ φ' φ'' : ℝ → ℝ}
    (hH : ∀ x, ∀ y ∈ posOrthant m, H x y = ∑ j : Fin m, φ (y j))
    (hφ : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t : ℝ, 0 < t → HasDerivAt φ' (φ'' t) t)
    (x : X) {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ posOrthant m)
    (v : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    yHess H x y v j = φ'' (y j) * v j := by
  let G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun w ↦ ∑ k : Fin m, φ' (w k) • EuclideanSpace.single k (1 : ℝ)
  have hev : yGrad H x =ᶠ[𝓝 y] G := by
    filter_upwards [(isOpen_posOrthant m).mem_nhds hy] with w hw
    ext k; rw [yGrad_of_sumCoord H hH hφ x hw]; simp [G, piLp_sum_apply, EuclideanSpace.single]
  have hG : HasFDerivAt G
      (∑ k : Fin m, (φ'' (y k) • EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
        (EuclideanSpace.single k (1 : ℝ))) y := by
    convert HasFDerivAt.sum (u := Finset.univ) fun k _ ↦
      ((hφ' (y k) (hy k)).comp_hasFDerivAt y
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt).smul_const (EuclideanSpace.single k (1 : ℝ))
    funext w; simp [G]
  rw [yHess_def, (hG.congr_of_eventuallyEq hev).fderiv, sum_apply]
  simp_rw [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  rw [piLp_sum_apply]; simp [EuclideanSpace.single]

/-- Separable coordinate-sum generators have diagonal Hessians on the positive orthant. -/
theorem isDiagHess_of_sumCoord {X : Type*} {m : ℕ}
    (H : X → EuclideanSpace ℝ (Fin m) → ℝ) {φ φ' φ'' : ℝ → ℝ}
    (hH : ∀ x, ∀ y ∈ posOrthant m, H x y = ∑ j : Fin m, φ (y j))
    (hφ : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t : ℝ, 0 < t → HasDerivAt φ' (φ'' t) t) :
    IsDiagHess H (posOrthant m) :=
  (isDiagHess_iff_apply H (posOrthant m)).mpr fun x y hy v j ↦ by
    rw [yHess_apply_of_sumCoord H hH hφ hφ' x hy v j,
      yHess_apply_of_sumCoord H hH hφ hφ' x hy _ j]
    simp [EuclideanSpace.single]

/-- Negative definiteness of the Hessian on the positive orthant when `φ'' < 0`. -/
theorem isNegDef_of_sumCoord {X : Type*} {m : ℕ}
    (H : X → EuclideanSpace ℝ (Fin m) → ℝ) {φ φ' φ'' : ℝ → ℝ}
    (hH : ∀ x, ∀ y ∈ posOrthant m, H x y = ∑ j : Fin m, φ (y j))
    (hφ : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t : ℝ, 0 < t → HasDerivAt φ' (φ'' t) t)
    (hneg : ∀ t : ℝ, 0 < t → φ'' t < 0) :
    IsNegDef H (posOrthant m) := by
  intro x y hy v hv
  have hinner : ⟪yHess H x y v, v⟫_ℝ = -∑ j : Fin m, (-φ'' (y j)) * (v j) ^ 2 := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [yHess_apply_of_sumCoord H hH hφ hφ' x hy v j, star_trivial]; ring
  rw [hinner, neg_lt_zero]
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin m, v j ≠ 0 := by by_contra! h0; exact hv (by ext j; exact h0 j)
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (neg_pos.mpr (hneg (y j) (hy j))).le
    (sq_nonneg _)) ⟨j₀, Finset.mem_univ j₀,
    mul_pos (neg_pos.mpr (hneg (y j₀) (hy j₀))) (sq_pos_of_ne_zero hj₀)⟩

/-- Concavity on the positive orthant for separable coordinate-sum generators with `φ'' ≤ 0`. -/
theorem concaveOn_of_sumCoord {X : Type*} {m : ℕ}
    (H : X → EuclideanSpace ℝ (Fin m) → ℝ) {φ φ' φ'' : ℝ → ℝ}
    (hH : ∀ x, ∀ y ∈ posOrthant m, H x y = ∑ j : Fin m, φ (y j))
    (hcont : ContinuousOn φ (Set.Ioi 0))
    (hφ : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t : ℝ, 0 < t → HasDerivAt φ' (φ'' t) t)
    (hnonpos : ∀ t : ℝ, 0 < t → φ'' t ≤ 0) (x : X) :
    ConcaveOn ℝ (posOrthant m) (H x) := by
  have h1d : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) φ := by
    refine concaveOn_of_deriv2_nonpos (convex_Ioi 0) hcont ?_ ?_ ?_
    · intro s (hs : s ∈ interior (Set.Ioi (0 : ℝ)))
      rw [interior_Ioi] at hs; exact (hφ s hs).differentiableAt.differentiableWithinAt
    · intro s (hs : s ∈ interior (Set.Ioi (0 : ℝ)))
      rw [interior_Ioi] at hs
      have hd1 : deriv φ =ᶠ[𝓝 s] φ' :=
        eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun u hu ↦ (hφ u hu).deriv
      exact ((hφ' s hs).differentiableAt.congr_of_eventuallyEq hd1).differentiableWithinAt
    · intro s (hs : s ∈ interior (Set.Ioi (0 : ℝ)))
      rw [interior_Ioi] at hs
      have hd1 : deriv φ =ᶠ[𝓝 s] φ' :=
        eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun u hu ↦ (hφ u hu).deriv
      rw [Function.iterate_succ_apply', Function.iterate_one, hd1.deriv_eq, (hφ' s hs).deriv]
      exact hnonpos s hs
  refine ⟨convex_posOrthant m, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  rw [hH x y₁ hy₁, hH x y₂ hy₂, hH x _ ((convex_posOrthant m) hy₁ hy₂ ha hb hab)]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ by simpa [smul_eq_mul] using h1d.2 (hy₁ j) (hy₂ j) ha hb hab

end Helpers

section FlipAndRatioMatching

/-- Spin value `±1` associated with a Boolean coordinate (`true ↦ 1`, `false ↦ -1`). -/
def spinVal (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem spinVal_true : spinVal true = 1 := rfl
@[simp] theorem spinVal_false : spinVal false = -1 := rfl
@[simp] theorem spinVal_not (b : Bool) : spinVal (!b) = -spinVal b := by cases b <;> simp
@[simp] theorem spinVal_mul_self (b : Bool) : spinVal b * spinVal b = 1 := by cases b <;> simp

/-- Coordinate-flip map `x^{(j)}` negating the `j`-th spin on `Fin p → Bool`. -/
def flipCoord {p : ℕ} (j : Fin p) (x : Fin p → Bool) : Fin p → Bool := Function.update x j (!x j)

theorem flipCoord_def {p : ℕ} (j : Fin p) (x : Fin p → Bool) :
    flipCoord j x = Function.update x j (!x j) := rfl

@[simp] theorem flipCoord_apply_self {p : ℕ} (j : Fin p) (x : Fin p → Bool) :
    flipCoord j x j = !x j := by simp [flipCoord]

theorem flipCoord_apply_ne {p : ℕ} {j k : Fin p} (hjk : k ≠ j) (x : Fin p → Bool) :
    flipCoord j x k = x k := by simp [flipCoord, hjk]

@[simp] theorem flipCoord_flipCoord {p : ℕ} (j : Fin p) (x : Fin p → Bool) :
    flipCoord j (flipCoord j x) = x := by
  ext k; by_cases hkj : k = j <;> simp [flipCoord_apply_ne, hkj]

theorem flipCoord_bijective {p : ℕ} (j : Fin p) : Function.Bijective (flipCoord (p := p) j) :=
  Function.Involutive.bijective (flipCoord_flipCoord (p := p) j)

/-- Coordinate-flip operator `L f(x) = (f(x^{(1)}), ..., f(x^{(p)}))ᵀ` on `{±1}^p`. -/
def flipL {p : ℕ} (f : (Fin p → Bool) → ℝ) (x : Fin p → Bool) : EuclideanSpace ℝ (Fin p) :=
  (WithLp.equiv 2 (Fin p → ℝ)).symm fun j ↦ f (flipCoord j x)

theorem flipL_def {p : ℕ} (f : (Fin p → Bool) → ℝ) (x : Fin p → Bool) :
    flipL f x = (WithLp.equiv 2 (Fin p → ℝ)).symm fun j ↦ f (flipCoord j x) := rfl

@[simp] theorem flipL_apply {p : ℕ} (f : (Fin p → Bool) → ℝ) (x : Fin p → Bool) (j : Fin p) :
    flipL f x j = f (flipCoord j x) := rfl

/-- Adjoint flip operator `L* V(x) = ∑_{j=1}^p V_j(x^{(j)})` on `{±1}^p`. -/
def flipLStar {p : ℕ} (V : (Fin p → Bool) → EuclideanSpace ℝ (Fin p)) (x : Fin p → Bool) : ℝ :=
  ∑ j : Fin p, V (flipCoord j x) j

theorem flipLStar_def {p : ℕ} (V : (Fin p → Bool) → EuclideanSpace ℝ (Fin p))
    (x : Fin p → Bool) : flipLStar V x = ∑ j : Fin p, V (flipCoord j x) j := rfl

@[simp] theorem flipLStar_apply {p : ℕ} (V : (Fin p → Bool) → EuclideanSpace ℝ (Fin p))
    (x : Fin p → Bool) : flipLStar V x = ∑ j : Fin p, V (flipCoord j x) j := rfl

theorem flip_isLinearOp (p : ℕ) : IsLinearOp Set.univ (flipL (p := p)) :=
  ⟨trivial, @fun _ _ _ _ ↦ trivial, @fun _ _ _ ↦ trivial,
    @fun _ _ _ _ ↦ by ext x j; simp, @fun _ _ _ ↦ by ext x j; simp⟩

theorem flipLStar_isLinearOp (p : ℕ) : IsLinearOp Set.univ (flipLStar (p := p)) :=
  ⟨trivial, @fun _ _ _ _ ↦ trivial, @fun _ _ _ ↦ trivial,
    @fun _ _ _ _ ↦ by ext x; simp [Finset.sum_add_distrib],
    @fun _ _ _ ↦ by ext x; simp [Finset.mul_sum]⟩

theorem flip_isAdjointPair (p : ℕ) :
    IsAdjointPair Measure.count Set.univ (flipL (p := p)) Set.univ flipLStar := by
  intro f _ V _ _ _
  rw [integral_count_eq_sum, integral_count_eq_sum]
  calc ∑ x : Fin p → Bool, f x * ∑ j : Fin p, V (flipCoord j x) j
      = ∑ j : Fin p, ∑ x : Fin p → Bool, f x * V (flipCoord j x) j := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ j : Fin p, ∑ x : Fin p → Bool, f (flipCoord j x) * V x j :=
          Finset.sum_congr rfl fun j _ ↦ Fintype.sum_bijective (flipCoord j)
            (flipCoord_bijective j) _ _ fun x ↦ by rw [flipCoord_flipCoord]
    _ = ∑ x : Fin p → Bool, ⟪V x, flipL f x⟫_ℝ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

/-- Closed-form Stein operator formula for `flipL` and separable generators on `{±1}^p`. -/
theorem flip_steinOp_eq_of_sumCoord {p d : ℕ}
    (H : (Fin p → Bool) → EuclideanSpace ℝ (Fin p) → ℝ) {φ φ' φ'' : ℝ → ℝ}
    (hH : ∀ x, ∀ y ∈ posOrthant p, H x y = ∑ j : Fin p, φ (y j))
    (hφ : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t : ℝ, 0 < t → HasDerivAt φ' (φ'' t) t)
    {q : EuclideanSpace ℝ (Fin d) → (Fin p → Bool) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hq : ∀ z, 0 < q θ z)
    (f : (Fin p → Bool) → ℝ) (x : Fin p → Bool) :
    steinOp flipL flipLStar H q θ f x =
      ∑ j : Fin p, -(φ'' (q θ x / q θ (flipCoord j x)) * (q θ x / q θ (flipCoord j x)) +
        φ'' (q θ (flipCoord j x) / q θ x) * (q θ (flipCoord j x) / q θ x) ^ 2) *
        (f (flipCoord j x) - f x) := by
  let u : (Fin p → Bool) → EuclideanSpace ℝ (Fin p) := fun z ↦ (q θ z)⁻¹ • flipL (q θ) z
  have hu_mem : ∀ z, u z ∈ posOrthant p := fun z j ↦
    mul_pos (inv_pos.mpr (hq z)) (hq (flipCoord j z))
  rw [steinOp_def, flipLStar_apply, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [yHess_apply_of_sumCoord H hH hφ hφ' (flipCoord j x) (hu_mem (flipCoord j x)) _ j,
    yHess_apply_of_sumCoord H hH hφ hφ' x (hu_mem x) _ j]
  have hqx : q θ x ≠ 0 := (hq x).ne'
  have hqfx : q θ (flipCoord j x) ≠ 0 := (hq (flipCoord j x)).ne'
  simp only [u, star_trivial, steinDiff_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    flipL_apply, flipCoord_flipCoord]
  rw [show (q θ (flipCoord j x))⁻¹ * q θ x = q θ x / q θ (flipCoord j x) by ring,
    show (q θ x)⁻¹ * q θ (flipCoord j x) = q θ (flipCoord j x) / q θ x by ring]
  field_simp [hqx, hqfx]; ring

/-- Ratio-matching generator `h(x, y) = ∑_{j=1}^p y_j / (4 + 4 y_j)`. -/
def ratioMatchingH {p : ℕ} (x : Fin p → Bool) (y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  sumCoordH (fun s : ℝ ↦ s / (4 + 4 * s)) x y

theorem ratioMatchingH_def {p : ℕ} (x : Fin p → Bool) (y : EuclideanSpace ℝ (Fin p)) :
    ratioMatchingH x y = ∑ j : Fin p, y j / (4 + 4 * y j) := rfl

private lemma hasDerivAt_ratioMatching_coord {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s / (4 + 4 * s)) (1 / (4 * (1 + t) ^ 2)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 4 + 4 * s) (0 + 4 * 1) t :=
    (hasDerivAt_const t (4 : ℝ)).fun_add ((hasDerivAt_id t).const_mul 4)
  refine ((hasDerivAt_id t).fun_div hd (by positivity)).congr_deriv ?_
  dsimp only [id]; field_simp; ring

private lemma hasDerivAt_ratioMatching_coord_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (1 : ℝ) / (4 * (1 + s) ^ 2)) (-1 / (2 * (1 + t) ^ 3)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 4 * (1 + s) ^ 2) (4 * (↑2 * (1 + t) ^ (2 - 1) * (0 + 1))) t :=
    (((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)).pow 2).const_mul 4
  refine ((hasDerivAt_const t (1 : ℝ)).fun_div hd (by positivity)).congr_deriv ?_
  field_simp; ring

@[simp] theorem yGrad_ratioMatchingH_apply {p : ℕ} (x : Fin p → Bool)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ posOrthant p) (j : Fin p) :
    yGrad ratioMatchingH x y j = 1 / (4 * (1 + y j) ^ 2) := by
  rw [yGrad_of_sumCoord ratioMatchingH (fun _ _ _ ↦ rfl)
    (fun _ ↦ hasDerivAt_ratioMatching_coord) x hy]; rfl

@[simp] theorem yHess_ratioMatchingH_apply {p : ℕ} (x : Fin p → Bool)
    {y : EuclideanSpace ℝ (Fin p)} (hy : y ∈ posOrthant p)
    (v : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    yHess ratioMatchingH x y v j = (-1 / (2 * (1 + y j) ^ 3)) * v j :=
  yHess_apply_of_sumCoord ratioMatchingH (fun _ _ _ ↦ rfl)
    (fun _ ↦ hasDerivAt_ratioMatching_coord)
    (fun _ ↦ hasDerivAt_ratioMatching_coord_deriv) x hy v j

theorem ratioMatchingH_isDiagHess (p : ℕ) :
    IsDiagHess (ratioMatchingH (p := p)) (posOrthant p) :=
  isDiagHess_of_sumCoord ratioMatchingH (fun _ _ _ ↦ rfl)
    (fun _ ↦ hasDerivAt_ratioMatching_coord) (fun _ ↦ hasDerivAt_ratioMatching_coord_deriv)

theorem ratioMatchingH_isNegDef (p : ℕ) :
    IsNegDef (ratioMatchingH (p := p)) (posOrthant p) :=
  isNegDef_of_sumCoord ratioMatchingH (fun _ _ _ ↦ rfl)
    (fun _ ↦ hasDerivAt_ratioMatching_coord) (fun _ ↦ hasDerivAt_ratioMatching_coord_deriv)
    fun s hs ↦ by
      rw [show (-1 : ℝ) / (2 * (1 + s) ^ 3) = -(1 / (2 * (1 + s) ^ 3)) by ring, neg_lt_zero]
      positivity

theorem ratioMatchingH_concaveOn {p : ℕ} (x : Fin p → Bool) :
    ConcaveOn ℝ (posOrthant p) (ratioMatchingH x) :=
  concaveOn_of_sumCoord ratioMatchingH (fun _ _ _ ↦ rfl)
    (continuousOn_id.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun s (hs : s ∈ Set.Ioi (0 : ℝ)) ↦ by dsimp; linarith [hs.out])
    (fun _ ↦ hasDerivAt_ratioMatching_coord) (fun _ ↦ hasDerivAt_ratioMatching_coord_deriv)
    (fun s hs ↦ by
      rw [show (-1 : ℝ) / (2 * (1 + s) ^ 3) = -(1 / (2 * (1 + s) ^ 3)) by ring, neg_nonpos]
      positivity) x

/-- Ratio-matching weight `w_{q, j}(x) = q(x^{(j)}) / (q(x) + q(x^{(j)}))`. -/
def ratioMatchingW {p : ℕ} (q : (Fin p → Bool) → ℝ) (j : Fin p) (x : Fin p → Bool) : ℝ :=
  q (flipCoord j x) / (q x + q (flipCoord j x))

theorem ratioMatchingW_def {p : ℕ} (q : (Fin p → Bool) → ℝ) (j : Fin p) (x : Fin p → Bool) :
    ratioMatchingW q j x = q (flipCoord j x) / (q x + q (flipCoord j x)) := rfl

theorem ratioMatchingW_add_flipCoord {p : ℕ} {q : (Fin p → Bool) → ℝ}
    (hq : ∀ z, 0 < q z) (j : Fin p) (x : Fin p → Bool) :
    ratioMatchingW q j x + ratioMatchingW q j (flipCoord j x) = 1 := by
  simp only [ratioMatchingW_def, flipCoord_flipCoord]
  have h1 : q x + q (flipCoord j x) ≠ 0 := (add_pos (hq x) (hq (flipCoord j x))).ne'
  have h2 : q (flipCoord j x) + q x ≠ 0 := (add_pos (hq (flipCoord j x)) (hq x)).ne'
  field_simp [h1, h2]; ring

/-- Explicit scoring rule formula for ratio matching: `S(x, q) = (1 / 2) ∑_j w_{q, j}(x)^2`. -/
theorem ratioMatching_scoringRule_eq {p : ℕ} {q : (Fin p → Bool) → ℝ}
    (hq : ∀ z, 0 < q z) (x : Fin p → Bool) :
    unifiedScoringRule flipL flipLStar ratioMatchingH x q =
      (1 / 2 : ℝ) * ∑ j : Fin p, ratioMatchingW q j x ^ 2 := by
  let u : (Fin p → Bool) → EuclideanSpace ℝ (Fin p) := fun z ↦ (q z)⁻¹ • flipL q z
  have hu_mem : ∀ z, u z ∈ posOrthant p := fun z j ↦
    mul_pos (inv_pos.mpr (hq z)) (hq (flipCoord j z))
  change ratioMatchingH x (u x) + flipLStar (fun z ↦ yGrad ratioMatchingH z (u z)) x -
    ⟪yGrad ratioMatchingH x (u x), u x⟫_ℝ = _
  rw [ratioMatchingH_def, flipLStar_apply, real_inner_comm,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [yGrad_ratioMatchingH_apply (flipCoord j x) (hu_mem (flipCoord j x)) j,
    yGrad_ratioMatchingH_apply x (hu_mem x) j]
  simp only [u, star_trivial, PiLp.smul_apply, smul_eq_mul, flipL_apply, flipCoord_flipCoord,
    ratioMatchingW_def]
  set a := q x; set b := q (flipCoord j x)
  have ha : a ≠ 0 := (hq x).ne'; have hb : b ≠ 0 := (hq (flipCoord j x)).ne'
  have hab : a + b ≠ 0 := (add_pos (hq x) (hq (flipCoord j x))).ne'
  rw [show 1 + b⁻¹ * a = (a + b) / b by field_simp; ring,
    show 1 + a⁻¹ * b = (a + b) / a by field_simp,
    show 4 + 4 * (a⁻¹ * b) = 4 * (a + b) / a by field_simp]
  field_simp; ring

/-- Explicit Stein operator formula for ratio matching. -/
theorem ratioMatching_steinOp_eq {p d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → (Fin p → Bool) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hq : ∀ z, 0 < q θ z)
    (f : (Fin p → Bool) → ℝ) (x : Fin p → Bool) :
    steinOp flipL flipLStar ratioMatchingH q θ f x =
      ∑ j : Fin p, ratioMatchingW (q θ) j x ^ 3 * (q θ x / q θ (flipCoord j x)) *
        (f (flipCoord j x) - f x) := by
  rw [flip_steinOp_eq_of_sumCoord ratioMatchingH (fun _ _ _ ↦ rfl)
    (fun _ ↦ hasDerivAt_ratioMatching_coord) (fun _ ↦ hasDerivAt_ratioMatching_coord_deriv) hq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [ratioMatchingW_def]
  set a := q θ x; set b := q θ (flipCoord j x)
  have ha : a ≠ 0 := (hq x).ne'; have hb : b ≠ 0 := (hq (flipCoord j x)).ne'
  have hab : a + b ≠ 0 := (add_pos (hq x) (hq (flipCoord j x))).ne'
  rw [show 1 + a / b = (a + b) / b by field_simp; ring,
    show 1 + b / a = (a + b) / a by field_simp]
  field_simp; ring

/-- Explicit scoring divergence formula for ratio matching. -/
theorem ratioMatching_scoringDivergence_eq {p d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → (Fin p → Bool) → ℝ}
    {θStar θ : EuclideanSpace ℝ (Fin d)}
    (hqStar : ∀ z, 0 < q θStar z) (hq : ∀ z, 0 < q θ z) :
    scoringDivergence Measure.count (unifiedScoringRule flipL flipLStar ratioMatchingH)
        (q θStar) (q θ) =
      (1 / 2 : ℝ) * ∑ j : Fin p, densityExpect Measure.count (q θStar) fun x ↦
        (ratioMatchingW (q θStar) j x - ratioMatchingW (q θ) j x) ^ 2 := by
  rw [scoringDivergence_def]
  simp only [densityExpect_def, integral_count_eq_sum,
    ratioMatching_scoringRule_eq hq, ratioMatching_scoringRule_eq hqStar]
  have hS : ∀ ϑ, (∑ x : Fin p → Bool, q θStar x *
      ((1 / 2 : ℝ) * ∑ j : Fin p, ratioMatchingW (q ϑ) j x ^ 2)) =
      (1 / 2 : ℝ) * ∑ j : Fin p, ∑ x : Fin p → Bool,
        q θStar x * ratioMatchingW (q ϑ) j x ^ 2 := by
    intro ϑ; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hS θ, hS θStar, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  let A : (Fin p → Bool) → ℝ := fun x ↦
    q θStar x * q θStar (flipCoord j x) / (q θStar x + q θStar (flipCoord j x))
  have hcross : ∀ ϑ, (∀ z, 0 < q ϑ z) →
      (∑ x : Fin p → Bool, q θStar x * ratioMatchingW (q θStar) j x * ratioMatchingW (q ϑ) j x) =
        (1 / 2 : ℝ) * ∑ x : Fin p → Bool, A x := fun ϑ hqϑ ↦ by
    have hprod : ∀ x, q θStar x * ratioMatchingW (q θStar) j x * ratioMatchingW (q ϑ) j x =
        A x * ratioMatchingW (q ϑ) j x := fun x ↦ by simp only [A, ratioMatchingW_def]; ring
    simp_rw [hprod]
    have hflip : (∑ x : Fin p → Bool, A x * ratioMatchingW (q ϑ) j x) =
        ∑ x : Fin p → Bool, A x * ratioMatchingW (q ϑ) j (flipCoord j x) :=
      Fintype.sum_bijective (flipCoord j) (flipCoord_bijective j) _ _ fun x ↦ by
        simp only [A, flipCoord_flipCoord]; ring
    have hsum2 : 2 * (∑ x : Fin p → Bool, A x * ratioMatchingW (q ϑ) j x) =
        ∑ x : Fin p → Bool, A x := by
      rw [two_mul]; nth_rw 2 [hflip]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [← mul_add, ratioMatchingW_add_flipCoord hqϑ j x, mul_one]
    linarith
  have h1 : (∑ x : Fin p → Bool, q θStar x * ratioMatchingW (q θStar) j x ^ 2) =
      (1 / 2 : ℝ) * ∑ x : Fin p → Bool, A x := by
    have hs : ∀ x, q θStar x * ratioMatchingW (q θStar) j x ^ 2 =
        q θStar x * ratioMatchingW (q θStar) j x * ratioMatchingW (q θStar) j x := fun x ↦ by ring
    simp_rw [hs]; exact hcross θStar hqStar
  have h2 : (∑ x : Fin p → Bool,
      q θStar x * (ratioMatchingW (q θStar) j x * ratioMatchingW (q θ) j x)) =
      (1 / 2 : ℝ) * ∑ x : Fin p → Bool, A x := by
    have hm : ∀ x, q θStar x * (ratioMatchingW (q θStar) j x * ratioMatchingW (q θ) j x) =
        q θStar x * ratioMatchingW (q θStar) j x * ratioMatchingW (q θ) j x := fun x ↦ by ring
    simp_rw [hm]; exact hcross θ hq
  have hexp : (∑ x : Fin p → Bool,
      q θStar x * (ratioMatchingW (q θStar) j x - ratioMatchingW (q θ) j x) ^ 2) =
      (∑ x : Fin p → Bool, q θStar x * ratioMatchingW (q θStar) j x ^ 2) -
      2 * (∑ x : Fin p → Bool,
        q θStar x * (ratioMatchingW (q θStar) j x * ratioMatchingW (q θ) j x)) +
      (∑ x : Fin p → Bool, q θStar x * ratioMatchingW (q θ) j x ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hexp, h1, h2]; ring

/-- Explicit Dirichlet form formula for ratio matching. -/
theorem ratioMatching_dirichletForm_eq {p d : ℕ}
    {q : EuclideanSpace ℝ (Fin d) → (Fin p → Bool) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (hq : ∀ z, 0 < q θ z)
    (f g : (Fin p → Bool) → ℝ) :
    dirichletForm Measure.count flipL ratioMatchingH q θ f g =
      (1 / 2 : ℝ) * ∑ j : Fin p, densityExpect Measure.count (q θ) fun x ↦
        ratioMatchingW (q θ) j x ^ 3 * (q θ x / q θ (flipCoord j x)) *
          (f (flipCoord j x) - f x) * (g (flipCoord j x) - g x) := by
  let u : (Fin p → Bool) → EuclideanSpace ℝ (Fin p) := fun z ↦ (q θ z)⁻¹ • flipL (q θ) z
  have hu_mem : ∀ z, u z ∈ posOrthant p := fun z j ↦
    mul_pos (inv_pos.mpr (hq z)) (hq (flipCoord j z))
  rw [dirichletForm_def]; simp only [densityExpect_def, integral_count_eq_sum]
  have hpt : ∀ x, -⟪yHess ratioMatchingH x (u x) (steinDiff flipL q θ f x),
      steinDiff flipL q θ g x⟫_ℝ =
      (1 / 2 : ℝ) * ∑ j : Fin p, ratioMatchingW (q θ) j x ^ 3 * (q θ x / q θ (flipCoord j x)) *
        (f (flipCoord j x) - f x) * (g (flipCoord j x) - g x) := fun x ↦ by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [yHess_ratioMatchingH_apply x (hu_mem x) (steinDiff flipL q θ f x) j]
    simp only [u, star_trivial, steinDiff_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      flipL_apply, ratioMatchingW_def]
    set a := q θ x; set b := q θ (flipCoord j x)
    have ha : a ≠ 0 := (hq x).ne'; have hb : b ≠ 0 := (hq (flipCoord j x)).ne'
    have hab : a + b ≠ 0 := (add_pos (hq x) (hq (flipCoord j x))).ne'
    rw [show 1 + a⁻¹ * b = (a + b) / a by field_simp]; field_simp
  calc -(∑ x : Fin p → Bool, q θ x * ⟪yHess ratioMatchingH x (u x) (steinDiff flipL q θ f x),
        steinDiff flipL q θ g x⟫_ℝ)
      = ∑ x : Fin p → Bool, ∑ j : Fin p,
          (1 / 2 : ℝ) * (q θ x * (ratioMatchingW (q θ) j x ^ 3 * (q θ x / q θ (flipCoord j x)) *
            (f (flipCoord j x) - f x) * (g (flipCoord j x) - g x))) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← mul_neg, hpt x, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (1 / 2 : ℝ) * ∑ j : Fin p, ∑ x : Fin p → Bool,
          q θ x * (ratioMatchingW (q θ) j x ^ 3 * (q θ x / q θ (flipCoord j x)) *
            (f (flipCoord j x) - f x) * (g (flipCoord j x) - g x)) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

private lemma const_of_flipCoord_eq {p : ℕ} {f : (Fin p → Bool) → ℝ}
    (hflip : ∀ (j : Fin p) (x : Fin p → Bool), f (flipCoord j x) = f x) :
    ∃ c : ℝ, f = fun _ ↦ c := by
  let x₀ : Fin p → Bool := fun _ ↦ false
  refine ⟨f x₀, funext fun x ↦ ?_⟩
  have hind : ∀ n : ℕ, ∀ y : Fin p → Bool,
      (Finset.univ.filter fun k : Fin p ↦ y k ≠ x₀ k).card = n → f y = f x₀ := by
    intro n; induction n with
    | zero =>
      intro y hy; have hyx₀ : y = x₀ := by
        ext k; by_contra hne
        exact Finset.notMem_empty k (Finset.card_eq_zero.mp hy ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      rw [hyx₀]
    | succ n ih =>
      intro y hy
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
        fun k : Fin p ↦ y k ≠ x₀ k).card)
      have hj_true : y j = true := by cases h : y j <;> simp_all
      have hsub : (Finset.univ.filter fun k : Fin p ↦ flipCoord j y k ≠ x₀ k) =
          (Finset.univ.filter fun k : Fin p ↦ y k ≠ x₀ k).erase j := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
        by_cases hkj : k = j <;> simp [flipCoord_apply_ne, hkj, hj_true, x₀]
      rw [← hflip j y, ih (flipCoord j y) (by
        rw [hsub, Finset.card_erase_of_mem hj, hy]; omega)]
  exact hind _ x rfl

/-- **Proposition.**
The coordinate-flip operator `flipL` satisfies `HasDKernel` on `(Fin p → Bool, Measure.count)`. -/
theorem hasDKernel_flip {p d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → (Fin p → Bool) → ℝ}
    (hq : ∀ θ ∈ Θ, ∀ x, 0 < q θ x) :
    HasDKernel Measure.count Θ q Set.univ (flipL (p := p)) := by
  intro θ hθ f _ _
  refine ⟨fun hDf ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [ae_eq_count_iff] at hDf
    obtain ⟨c, rfl⟩ := const_of_flipCoord_eq fun j x ↦ by
      have h0 : steinDiff flipL q θ f x j = 0 := congrArg (fun v ↦ v j) (congrFun hDf x)
      simp only [steinDiff_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, flipL_apply] at h0
      have h2 := (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (hq θ hθ x).ne')
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
        q θ (flipCoord j x) * (f (flipCoord j x) - f x) = 0)).resolve_left
        (hq θ hθ (flipCoord j x)).ne')
    exact ⟨c, EventuallyEq.rfl⟩
  · rw [ae_eq_count_iff] at hc; subst hc; rw [ae_eq_count_iff]; ext x j; simp [steinDiff_def]

/-- **Proposition.**
For `flipL` and `flipLStar` on `{±1}^p`, if `h_{yy}(x, y)` is negative definite and diagonal on
`Y`, and there exists a strictly increasing `Ψ : (0, ∞) → ℝ` with `Ψ(q_{θ*} / q_θ) ∈ F_θ` for
all `θ*, θ ∈ Θ`, then `(A_θ, F_θ)` is a Stein pair. -/
theorem isSteinPair_flip_of_strictMono {p d : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {q : EuclideanSpace ℝ (Fin d) → (Fin p → Bool) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin p))}
    {h : (Fin p → Bool) → EuclideanSpace ℝ (Fin p) → ℝ}
    (hp : IsParametricDensityModel Measure.count Θ q)
    (huY : ∀ θ ∈ Θ, ∀ x, (q θ x)⁻¹ • flipL (q θ) x ∈ Y)
    (hNegDef : IsNegDef h Y) (hDiag : IsDiagHess h Y)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    {Fθ : Set ((Fin p → Bool) → ℝ)}
    (hClass : IsSteinClass Measure.count Θ q Set.univ flipL Set.univ flipLStar h θ Fθ)
    {Ψ : ℝ → ℝ} (hΨ : StrictMonoOn Ψ (Set.Ioi 0))
    (hΨMem : ∀ θStar ∈ Θ, (fun x ↦ Ψ (q θStar x / q θ x)) ∈ Fθ) :
    IsSteinPair Measure.count Θ flipL flipLStar h q θ Fθ := by
  intro θStar hθStar
  refine ⟨fun hZero ↦ ?_, fun hEq f hf ↦ ?_⟩
  · let r : (Fin p → Bool) → ℝ := fun x ↦ q θStar x / q θ x
    let fθ : (Fin p → Bool) → ℝ := fun x ↦ Ψ (r x)
    let u : EuclideanSpace ℝ (Fin d) → (Fin p → Bool) → EuclideanSpace ℝ (Fin p) :=
      fun ϑ x ↦ (q ϑ x)⁻¹ • flipL (q ϑ) x
    let V : (Fin p → Bool) → EuclideanSpace ℝ (Fin p) :=
      fun x ↦ yHess h x (u θ x) (steinDiff flipL q θ fθ x)
    have hadj : (∑ x : Fin p → Bool, q θStar x * flipLStar V x) =
        ∑ x : Fin p → Bool, ⟪V x, flipL (q θStar) x⟫_ℝ := by
      simpa only [integral_count_eq_sum] using flip_isAdjointPair p (q θStar) trivial V trivial
        (integrable_count_finite _) (integrable_count_finite _)
    have hExp : densityExpect Measure.count (q θStar) (steinOp flipL flipLStar h q θ fθ) =
        ∑ x : Fin p → Bool, q θStar x * ⟪V x, u θStar x - u θ x⟫_ℝ := by
      rw [densityExpect_def, integral_count_eq_sum]
      simp only [steinOp_def, mul_sub, Finset.sum_sub_distrib]
      rw [hadj, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hi : ⟪V x, flipL (q θStar) x⟫_ℝ = q θStar x * ⟪V x, u θStar x⟫_ℝ := by
        dsimp only [u]
        rw [← real_inner_smul_right, smul_smul, mul_inv_cancel₀ (hp.pos hθStar x).ne', one_smul]
      rw [hi, inner_sub_right]; ring
    have hdiag_apply := (isDiagHess_iff_apply h Y).mp hDiag
    let diagH : (Fin p → Bool) → Fin p → ℝ :=
      fun x j ↦ (yHess h x (u θ x) (EuclideanSpace.single j 1)) j
    have hdiag_neg : ∀ x j, diagH x j < 0 := fun x j ↦ by
      have h1 : (EuclideanSpace.single j (1 : ℝ)) ≠ 0 := fun h0 ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v j) h0
        simp [EuclideanSpace.single] at this
      simpa [diagH, EuclideanSpace.inner_single_right] using
        hNegDef x (u θ x) (huY θ hθ x) (EuclideanSpace.single j 1) h1
    let term : (Fin p → Bool) → Fin p → ℝ := fun x j ↦
      -(q θ x * diagH x j * (q θ (flipCoord j x) / q θ x) ^ 2 *
        (Ψ (r (flipCoord j x)) - Ψ (r x)) * (r (flipCoord j x) - r x))
    have hterm_eq : ∀ x j,
        q θStar x * (V x j * (u θStar x j - u θ x j)) = -term x j := fun x j ↦ by
      rw [hdiag_apply x (u θ x) (huY θ hθ x) (steinDiff flipL q θ fθ x) j]
      have hqx : q θ x ≠ 0 := (hp.pos hθ x).ne'
      have hqfx : q θ (flipCoord j x) ≠ 0 := (hp.pos hθ (flipCoord j x)).ne'
      have hqsx : q θStar x ≠ 0 := (hp.pos hθStar x).ne'
      simp only [term, diagH, steinDiff_def, u, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        flipL_apply, fθ, r]
      field_simp [hqx, hqfx, hqsx]
    have hSumZero : (∑ x : Fin p → Bool, ∑ j : Fin p, term x j) = 0 := by
      have h0 := hZero fθ (hΨMem θStar hθStar)
      rw [hExp] at h0
      have h0' : (∑ x : Fin p → Bool, ∑ j : Fin p, -term x j) = 0 := by
        rw [← h0]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← hterm_eq x j]; simp only [star_trivial, PiLp.sub_apply]; ring
      have h0'' : (∑ x : Fin p → Bool, ∑ j : Fin p, -term x j) =
          -(∑ x : Fin p → Bool, ∑ j : Fin p, term x j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_neg_distrib]
      linarith
    have hterm_nn : ∀ x j, 0 ≤ term x j := fun x j ↦ by
      have hr1 : 0 < r x := div_pos (hp.pos hθStar x) (hp.pos hθ x)
      have hr2 : 0 < r (flipCoord j x) :=
        div_pos (hp.pos hθStar (flipCoord j x)) (hp.pos hθ (flipCoord j x))
      have hmono : 0 ≤ (Ψ (r (flipCoord j x)) - Ψ (r x)) * (r (flipCoord j x) - r x) := by
        rcases lt_trichotomy (r x) (r (flipCoord j x)) with hlt | heq | hgt
        · exact mul_nonneg (sub_nonneg.mpr (hΨ hr1 hr2 hlt).le) (sub_nonneg.mpr hlt.le)
        · simp [heq]
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hΨ hr2 hr1 hgt).le)
            (sub_nonpos.mpr hgt.le)
      have hneg : q θ x * diagH x j * (q θ (flipCoord j x) / q θ x) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg (hp.pos hθ x) (hdiag_neg x j)).le
          (sq_nonneg _)
      dsimp only [term]; nlinarith
    have hall0 : ∀ x j, term x j = 0 := fun x j ↦ by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun x' _ ↦
        Finset.sum_nonneg fun j' _ ↦ hterm_nn x' j')] at hSumZero
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ hterm_nn x j')).mp
        (hSumZero x (Finset.mem_univ x)) j (Finset.mem_univ j)
    obtain ⟨c, hc⟩ := const_of_flipCoord_eq fun j x ↦ by
      have hprod : (q θ x * diagH x j * (q θ (flipCoord j x) / q θ x) ^ 2) *
          ((Ψ (r (flipCoord j x)) - Ψ (r x)) * (r (flipCoord j x) - r x)) = 0 := by
        have := hall0 x j; dsimp only [term] at this; linarith
      have hfac : q θ x * diagH x j * (q θ (flipCoord j x) / q θ x) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hp.pos hθ x).ne' (hdiag_neg x j).ne)
          (pow_ne_zero 2 (div_ne_zero (hp.pos hθ (flipCoord j x)).ne' (hp.pos hθ x).ne'))
      have hright := (mul_eq_zero.mp hprod).resolve_left hfac
      by_contra hne
      have hr1 : 0 < r x := div_pos (hp.pos hθStar x) (hp.pos hθ x)
      have hr2 : 0 < r (flipCoord j x) :=
        div_pos (hp.pos hθStar (flipCoord j x)) (hp.pos hθ (flipCoord j x))
      rcases lt_trichotomy (r x) (r (flipCoord j x)) with hlt | heq | hgt
      · exact absurd hright (mul_ne_zero (sub_ne_zero.mpr (hΨ hr1 hr2 hlt).ne')
          (sub_ne_zero.mpr hlt.ne'))
      · exact hne heq.symm
      · exact absurd hright (mul_ne_zero (sub_ne_zero.mpr (hΨ hr2 hr1 hgt).ne)
          (sub_ne_zero.mpr hgt.ne))
    have hp_mul : q θStar = fun x ↦ c * q θ x :=
      funext fun x ↦ (div_eq_iff (hp.pos hθ x).ne').mp (congrFun hc x)
    have h1 : (∑ x : Fin p → Bool, q θStar x) = 1 := by
      simpa [integral_count_eq_sum] using hp.integral_eq_one hθStar
    have h2 : (∑ x : Fin p → Bool, q θ x) = 1 := by
      simpa [integral_count_eq_sum] using hp.integral_eq_one hθ
    have h3 : (∑ x : Fin p → Bool, q θStar x) = c * ∑ x : Fin p → Bool, q θ x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ congrFun hp_mul x
    rw [h1, h2, mul_one] at h3
    exact ((hp.ae_eq_iff hθStar hθ).mp (ae_eq_count_iff.mpr (funext fun x ↦ by
      rw [congrFun hp_mul x, ← h3, one_mul]))).symm
  · subst hEq
    exact densityExpect_steinOp_eq_zero hp (flip_isAdjointPair p) hθ trivial (hClass.1 hf)

end FlipAndRatioMatching

end Papers.arxiv_2610_29510

end
