module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Srijan Chattopadhyay, Sifan Liu, and Snigdha Panigrahi, "On the optimality of antithetic
randomization for cross-validation", arXiv:2608.08089 (2026-08-08),
https://arxiv.org/abs/2608.08089. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_08089.Defs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Matrix Antithetic Randomization Schemes and Examples

Formalizes the general matrix-based construction of antithetic normal randomization schemes
(Proposition 4.1) and the three concrete instantiations: the jointly normal centering scheme
(Example 4.1), the balanced Rademacher sign scheme for even fold counts (Example 4.2), and the
cyclic block-rotation scheme for even dimensions (Example 4.3).

## Main declarations

- **General matrix recipe**: `IsMatrixAntitheticScheme`, `isMatrixAntitheticScheme_iff`,
  `antitheticOmega`, `antitheticOmega_def`, `antitheticOmega_apply`,
  `measurable_antitheticOmega`, `sum_antitheticOmega_eq_zero`,
  `IsMatrixAntitheticScheme.isExchangeableNormalRandomization`.
- **Jointly normal scheme**: `JointNormalSpace`, `uniformPermMeasure`, `uniformPermMeasure_def`,
  `centeringMatrix`, `centeringMatrix_def`, `centeringMatrix_apply`, `jointNormalMeasure`,
  `jointNormalMeasure_def`, `jointNormalY`, `jointNormalY_def`, `jointNormalY_apply`,
  `jointNormalZ`, `jointNormalZ_def`, `jointNormalZ_apply`, `jointNormalM`, `jointNormalM_def`,
  `jointNormalM_apply`, `jointNormalM_mul_transpose_eq`, `isMatrixAntitheticScheme_jointNormal`,
  `hasGaussianLaw_jointNormalOmega`.
- **Balanced Rademacher scheme**: `BalancedRademacher`, `balancedRademacherEquivBool`,
  `BalancedRademacher.permute`, `BalancedRademacher.permute_def`,
  `BalancedRademacher.permute_apply`, `nonempty_balancedRademacher_of_even`,
  `uniformBalancedRademacherMeasure`, `uniformBalancedRademacherMeasure_def`, `RademacherSpace`,
  `rademacherMeasure`, `rademacherMeasure_def`, `rademacherY`, `rademacherY_def`,
  `rademacherY_apply`, `rademacherZ`, `rademacherZ_def`, `rademacherZ_apply`, `rademacherM`,
  `rademacherM_def`, `rademacherM_apply`, `isMatrixAntitheticScheme_rademacher`,
  `rademacher_nonnormal_sharpness`.
- **Cyclic rotation scheme**: `rot2`, `rot2_def`, `rot2_apply`, `rot2_zero`, `rot2_transpose`,
  `rot2_mul_rot2`, `rot2_pow`, `rot2_mul_transpose_eq_one`, `sum_rot2_pow_two_pi_div_eq_zero`,
  `blockDiag2`, `blockDiag2_def`, `blockDiag2_apply`, `cyclicRotMatrix`, `cyclicRotMatrix_def`,
  `cyclicRotMatrix_apply`, `RotationSpace`, `rotationMeasure`, `rotationMeasure_def`,
  `rotationY`, `rotationY_def`, `rotationY_apply`, `rotationZ`, `rotationZ_def`,
  `rotationZ_apply`, `rotationM`, `rotationM_def`, `rotationM_apply`,
  `isMatrixAntitheticScheme_rotation`.

## Source correspondence

- `main.tex` (`arXiv:2608.08089`), Section 4 and Appendix A.3:
  - Proposition 4.1 (, proof ):
    `IsMatrixAntitheticScheme`, `antitheticOmega`,
    `IsMatrixAntitheticScheme.isExchangeableNormalRandomization`;
  - Example 4.1: `JointNormalSpace`, `centeringMatrix`,
    `jointNormalMeasure`, `jointNormalY`, `jointNormalZ`, `jointNormalM`,
    `jointNormalM_mul_transpose_eq`, `isMatrixAntitheticScheme_jointNormal`,
    `hasGaussianLaw_jointNormalOmega`;
  - Example 4.2: `BalancedRademacher`, `rademacherMeasure`,
    `rademacherY`, `rademacherZ`, `rademacherM`, `isMatrixAntitheticScheme_rademacher`,
    `rademacher_nonnormal_sharpness`;
  - Example 4.3: `rot2`, `cyclicRotMatrix`, `rotationMeasure`,
    `rotationY`, `rotationZ`, `rotationM`, `isMatrixAntitheticScheme_rotation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2608_08089

/-! ### 1. Scoped Permutation Measure Space and Shared Helpers -/

section PermMeasure

/-- Discrete measurable space on permutations `Equiv.Perm (Fin K)`. -/
scoped instance instMeasurableSpacePerm (K : ℕ) : MeasurableSpace (Equiv.Perm (Fin K)) :=
  ⊤

/-- Every set of permutations in `Equiv.Perm (Fin K)` is measurable. -/
scoped instance instDiscreteMeasurableSpacePerm (K : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin K)) :=
  ⟨fun _ ↦ trivial⟩

/-- Singletons in `Equiv.Perm (Fin K)` are measurable. -/
scoped instance instMeasurableSingletonClassPerm (K : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin K)) :=
  ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure on `Equiv.Perm (Fin K)`. -/
def uniformPermMeasure (K : ℕ) : Measure (Equiv.Perm (Fin K)) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Unfolding lemma for `uniformPermMeasure`. -/
theorem uniformPermMeasure_def (K : ℕ) :
    uniformPermMeasure K = ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm (Fin K))) := by
  rfl

/-- `uniformPermMeasure K` is a probability measure for every `K`. -/
theorem isProbabilityMeasure_uniformPermMeasure (K : ℕ) :
    IsProbabilityMeasure (uniformPermMeasure K) :=
  ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ

private lemma uniformOn_univ_map_equiv {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (e : α ≃ α) :
    (ProbabilityTheory.uniformOn (Set.univ : Set α)).map e =
      ProbabilityTheory.uniformOn (Set.univ : Set α) := by
  let := Fintype.ofFinite α
  ext s hs
  rw [Measure.map_apply (measurable_of_countable e) hs, ProbabilityTheory.uniformOn_univ,
    ProbabilityTheory.uniformOn_univ]
  congr 1
  have hpre : e ⁻¹' s = e.symm '' s := by
    ext x
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  rw [Measure.count_apply (measurable_of_countable e hs), Measure.count_apply hs, hpre,
    e.symm.injective.encard_image s]

private lemma measurable_of_discrete_right {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    {f : α × β → γ} (hf : ∀ b : β, Measurable (fun a ↦ f (a, b))) :
    Measurable f := by
  intro s hs
  have heq : f ⁻¹' s = ⋃ b : β, ((fun a ↦ f (a, b)) ⁻¹' s) ×ˢ ({b} : Set β) := by
    ext ⟨a, b⟩; simp [Set.mem_iUnion, Set.mem_prod]
  rw [heq]
  exact MeasurableSet.iUnion fun b ↦ ((hf b) hs).prod (measurableSet_singleton b)

private lemma indepFun_third_second_of_prod {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    IndepFun (fun p : α × β × γ ↦ p.2.2) (fun p : α × β × γ ↦ p.2.1) (μ.prod (ν.prod ρ)) := by
  have hsub : IndepFun (Prod.snd : β × γ → γ) Prod.fst (ν.prod ρ) :=
    (indepFun_prod₀ measurable_id.aemeasurable measurable_id.aemeasurable).symm
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable measurable_fst.aemeasurable]
    at hsub
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
  have hsnd : MeasurePreserving (Prod.snd : α × β × γ → β × γ) (μ.prod (ν.prod ρ)) (ν.prod ρ) :=
    measurePreserving_snd
  have h1 : (μ.prod (ν.prod ρ)).map (fun p : α × β × γ ↦ (p.2.2, p.2.1)) =
      (ν.prod ρ).map (fun q : β × γ ↦ (q.2, q.1)) := by
    calc (μ.prod (ν.prod ρ)).map ((fun q : β × γ ↦ (q.2, q.1)) ∘ Prod.snd)
        = ((μ.prod (ν.prod ρ)).map Prod.snd).map (fun q : β × γ ↦ (q.2, q.1)) :=
          (Measure.map_map (measurable_snd.prodMk measurable_fst) measurable_snd).symm
      _ = (ν.prod ρ).map (fun q : β × γ ↦ (q.2, q.1)) := by rw [hsnd.map_eq]
  have h2 : (μ.prod (ν.prod ρ)).map (fun p : α × β × γ ↦ p.2.2) = (ν.prod ρ).map Prod.snd := by
    calc (μ.prod (ν.prod ρ)).map (Prod.snd ∘ Prod.snd)
        = ((μ.prod (ν.prod ρ)).map Prod.snd).map Prod.snd :=
          (Measure.map_map measurable_snd measurable_snd).symm
      _ = (ν.prod ρ).map Prod.snd := by rw [hsnd.map_eq]
  have h3 : (μ.prod (ν.prod ρ)).map (fun p : α × β × γ ↦ p.2.1) = (ν.prod ρ).map Prod.fst := by
    calc (μ.prod (ν.prod ρ)).map (Prod.fst ∘ Prod.snd)
        = ((μ.prod (ν.prod ρ)).map Prod.snd).map Prod.fst :=
          (Measure.map_map measurable_fst measurable_snd).symm
      _ = (ν.prod ρ).map Prod.fst := by rw [hsnd.map_eq]
  rw [h1, h2, h3, hsub]

end PermMeasure

/-! ### 2. General Matrix Construction of Antithetic Randomization Schemes (Proposition 4.1) -/

section MatrixAntitheticScheme

/-- Matrix-based antithetic randomization hypotheses: `K ≥ 2`, `d ≥ n`, `σ > 0`,
`Z ~ N(0, σ² I_d)`, an exchangeable family of random matrices `M = (M¹,…,Mᴷ)` independent of `Z`
such that `(Z, M)` is independent of `Y`, each `M k` is a co-isometry `M k * (M k)ᵀ = 1`, and
`∑ k, M k = 0`. -/
structure IsMatrixAntitheticScheme {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin n))
    (Z : Ω → EuclideanSpace ℝ (Fin d))
    (M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ) (σ : ℝ) : Prop where
  /-- At least two folds are used. -/
  two_le_folds : 2 ≤ K
  /-- Ambient Gaussian dimension is at least the data dimension. -/
  dim_le : n ≤ d
  /-- Noise standard deviation is strictly positive. -/
  sigma_pos : 0 < σ
  /-- The pair `(Z, M)` is independent of the data vector `Y`. -/
  indep_data : IndepFun (fun x ↦ (Z x, fun k ↦ M k x)) Y P
  /-- The random matrix family `M` is independent of `Z`. -/
  indep_matrices_Z : IndepFun (fun x k ↦ M k x) Z P
  /-- `Z` has distribution `N(0, σ² I_d)`. -/
  law_Z : HasLaw Z (multivariateGaussian 0 (σ ^ 2 • 1)) P
  /-- Each random matrix `M k` is measurable. -/
  measurable_M : ∀ k : Fin K, Measurable (M k)
  /-- The family `(M¹,…,Mᴷ)` is exchangeable under `P`. -/
  exchangeable_M : TauCeti.Probability.ExchangeableFamily P M
  /-- Every matrix `M k` is a co-isometry `M k * (M k)ᵀ = 1`. -/
  coisometry : ∀ k : Fin K, ∀ x : Ω, M k x * (M k x)ᵀ = 1
  /-- The random matrices sum identically to zero. -/
  sum_zero : ∀ x : Ω, ∑ k : Fin K, M k x = 0

/-- Equivalence characterization of `IsMatrixAntitheticScheme`. -/
theorem isMatrixAntitheticScheme_iff {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin n))
    (Z : Ω → EuclideanSpace ℝ (Fin d))
    (M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ) (σ : ℝ) :
    IsMatrixAntitheticScheme P Y Z M σ ↔
      2 ≤ K ∧ n ≤ d ∧ 0 < σ ∧
        IndepFun (fun x ↦ (Z x, fun k ↦ M k x)) Y P ∧
        IndepFun (fun x k ↦ M k x) Z P ∧
        HasLaw Z (multivariateGaussian 0 (σ ^ 2 • 1)) P ∧
        (∀ k : Fin K, Measurable (M k)) ∧
        TauCeti.Probability.ExchangeableFamily P M ∧
        (∀ k : Fin K, ∀ x : Ω, M k x * (M k x)ᵀ = 1) ∧
        (∀ x : Ω, ∑ k : Fin K, M k x = 0) :=
  ⟨fun h ↦ ⟨h.two_le_folds, h.dim_le, h.sigma_pos, h.indep_data, h.indep_matrices_Z, h.law_Z,
      h.measurable_M, h.exchangeable_M, h.coisometry, h.sum_zero⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-- Randomization vectors `ω k x = (M k x) Z x` generated by a matrix family `M` and `Z`. -/
def antitheticOmega {Ω : Type*} {n d K : ℕ}
    (M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ)
    (Z : Ω → EuclideanSpace ℝ (Fin d)) :
    Fin K → Ω → EuclideanSpace ℝ (Fin n) :=
  fun k x ↦ (M k x).toEuclideanLin (Z x)

/-- Unfolding lemma for `antitheticOmega`. -/
theorem antitheticOmega_def {Ω : Type*} {n d K : ℕ}
    (M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ)
    (Z : Ω → EuclideanSpace ℝ (Fin d)) :
    antitheticOmega M Z = fun k x ↦ (M k x).toEuclideanLin (Z x) := by
  rfl

/-- Pointwise evaluation of `antitheticOmega`. -/
@[simp, grind =]
theorem antitheticOmega_apply {Ω : Type*} {n d K : ℕ}
    (M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ)
    (Z : Ω → EuclideanSpace ℝ (Fin d)) (k : Fin K) (x : Ω) :
    antitheticOmega M Z k x = (M k x).toEuclideanLin (Z x) := by
  rfl

private lemma measurable_toEuclideanLin_comp {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {A : Ω → Matrix (Fin n) (Fin d) ℝ} {v : Ω → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable A) (hv : Measurable v) :
    Measurable (fun x ↦ (A x).toEuclideanLin (v x)) := by
  have heq : (fun x ↦ (A x).toEuclideanLin (v x)) =
      fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ ∑ j : Fin d, A x i j * v x j) := by
    ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).mul
    ((EuclideanSpace.proj j).continuous.measurable.comp hv)

/-- Measurability of `antitheticOmega M Z k`. -/
@[fun_prop]
theorem measurable_antitheticOmega {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hM : ∀ k : Fin K, Measurable (M k)) (hZ : Measurable Z) (k : Fin K) :
    Measurable (antitheticOmega M Z k) := by
  rw [antitheticOmega_def]; exact measurable_toEuclideanLin_comp (hM k) hZ

/-- When `∑ k, M k x = 0`, the generated randomization vectors satisfy `∑ k, ω k x = 0`. -/
theorem sum_antitheticOmega_eq_zero {Ω : Type*} {n d K : ℕ}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ} {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hsum : ∀ x : Ω, ∑ k : Fin K, M k x = 0) (x : Ω) :
    ∑ k : Fin K, antitheticOmega M Z k x = 0 := by
  ext i
  have hproj : (∑ k : Fin K, antitheticOmega M Z k x) i =
      ∑ k : Fin K, (antitheticOmega M Z k x) i :=
    map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) (fun k ↦ antitheticOmega M Z k x) Finset.univ
  have hcoord (k : Fin K) : (antitheticOmega M Z k x) i = ∑ j : Fin d, M k x i j * Z x j := by
    simp [antitheticOmega_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hproj]
  simp_rw [hcoord]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  have hM : (∑ k : Fin K, M k x) i j = 0 := by rw [hsum x]; rfl
  simp only [Matrix.sum_apply] at hM
  rw [hM, zero_mul]

private lemma memLp_coord_antithetic {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) (i : Fin n) :
    MemLp (fun x ↦ X x i) 2 P := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    hX.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)

/-- Any matrix-based scheme `IsMatrixAntitheticScheme` produces an exchangeable normal
randomization scheme `IsExchangeableNormalRandomization` with equicorrelation `ρ = -1 / (K - 1)`. -/
theorem IsMatrixAntitheticScheme.isExchangeableNormalRandomization
    {Ω : Type*} [MeasurableSpace Ω] {n d K : ℕ}
    {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    {M : Fin K → Ω → Matrix (Fin n) (Fin d) ℝ} {σ : ℝ}
    (h : IsMatrixAntitheticScheme P Y Z M σ) :
    IsExchangeableNormalRandomization P Y (antitheticOmega M Z) σ (-(1 / ((K : ℝ) - 1))) := by
  have hP : IsProbabilityMeasure P := h.law_Z.isProbabilityMeasure
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.two_le_folds; omega)
  have hK1 : 0 < (K : ℝ) - 1 := by
    have hk : (2 : ℝ) ≤ K := by exact_mod_cast h.two_le_folds
    linarith
  have hrho : -(1 / ((K : ℝ) - 1)) ∈ Set.Icc (-(1 / ((K : ℝ) - 1))) 1 :=
    ⟨le_rfl, by linarith [div_nonneg zero_le_one hK1.le]⟩
  have hindep_Y : IndepFun (fun x k ↦ antitheticOmega M Z k x) Y P := by
    let φ : EuclideanSpace ℝ (Fin d) × (Fin K → Matrix (Fin n) (Fin d) ℝ) →
        Fin K → EuclideanSpace ℝ (Fin n) :=
      fun p k ↦ (p.2 k).toEuclideanLin p.1
    have hφ : Measurable φ := Measurable.of_eval fun k ↦
      measurable_toEuclideanLin_comp ((measurable_pi_apply k).comp measurable_snd) measurable_fst
    exact h.indep_data.comp hφ measurable_id
  have hexch : TauCeti.Probability.ExchangeableFamily P (antitheticOmega M Z) := by
    have hω_ae : ∀ k : Fin K, AEMeasurable (antitheticOmega M Z k) P := fun k ↦ by
      have hf : antitheticOmega M Z k =
          (fun p : Matrix (Fin n) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
            p.1.toEuclideanLin p.2) ∘ fun x ↦ (M k x, Z x) := by ext x i; rfl
      rw [hf]
      exact (measurable_toEuclideanLin_comp measurable_fst measurable_snd).comp_aemeasurable
        ((h.measurable_M k).aemeasurable.prodMk h.law_Z.aemeasurable)
    rw [exchangeableFamily_fin_iff_perm hω_ae]
    intro π
    have hM_meas : Measurable (fun x k ↦ M k x) := Measurable.of_eval h.measurable_M
    have hM_perm : P.map (fun x k ↦ M (π k) x) = P.map (fun x k ↦ M k x) :=
      (exchangeableFamily_fin_iff_perm fun k ↦ (h.measurable_M k).aemeasurable).mp
        h.exchangeable_M π
    have hprod_perm :
        P.map (fun x ↦ ((fun k ↦ M (π k) x), Z x)) = P.map (fun x ↦ ((fun k ↦ M k x), Z x)) := by
      let permAct : (Fin K → Matrix (Fin n) (Fin d) ℝ) → (Fin K → Matrix (Fin n) (Fin d) ℝ) :=
        fun m k ↦ m (π k)
      have hpermAct : Measurable permAct := Measurable.of_eval fun k ↦ measurable_pi_apply (π k)
      have h1 := (indepFun_iff_map_prod_eq_prod_map_map (hpermAct.comp hM_meas).aemeasurable
        h.law_Z.aemeasurable).mp (h.indep_matrices_Z.comp hpermAct measurable_id)
      have h2 := (indepFun_iff_map_prod_eq_prod_map_map hM_meas.aemeasurable
        h.law_Z.aemeasurable).mp h.indep_matrices_Z
      dsimp only [permAct, Function.comp_def] at h1
      rw [h1, h2, hM_perm]
    let evalFam : (Fin K → Matrix (Fin n) (Fin d) ℝ) × EuclideanSpace ℝ (Fin d) →
        Fin K → EuclideanSpace ℝ (Fin n) :=
      fun p k ↦ (p.1 k).toEuclideanLin p.2
    have heval : Measurable evalFam := Measurable.of_eval fun k ↦
      measurable_toEuclideanLin_comp ((measurable_pi_apply k).comp measurable_fst) measurable_snd
    have hae_Z : AEMeasurable (fun x ↦ ((fun k ↦ M k x), Z x)) P :=
      hM_meas.aemeasurable.prodMk h.law_Z.aemeasurable
    have hae_perm : AEMeasurable (fun x ↦ ((fun k ↦ M (π k) x), Z x)) P :=
      (Measurable.of_eval fun k ↦ h.measurable_M (π k)).aemeasurable.prodMk h.law_Z.aemeasurable
    change P.map (evalFam ∘ fun x ↦ ((fun k ↦ M (π k) x), Z x)) =
      P.map (evalFam ∘ fun x ↦ ((fun k ↦ M k x), Z x))
    rw [← AEMeasurable.map_map_of_aemeasurable heval.aemeasurable hae_perm,
      ← AEMeasurable.map_map_of_aemeasurable heval.aemeasurable hae_Z, hprod_perm]
  have hmarg (k : Fin K) :
      HasLaw (antitheticOmega M Z k) (multivariateGaussian 0 (σ ^ 2 • 1)) P := by
    have hind_k : IndepFun (M k) Z P :=
      h.indep_matrices_Z.comp (measurable_pi_apply k) measurable_id
    have hprod_eq : P.map (fun x ↦ (M k x, Z x)) =
        (P.map (M k)).prod (multivariateGaussian 0 (σ ^ 2 • 1)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (h.measurable_M k).aemeasurable
        h.law_Z.aemeasurable).mp hind_k, h.law_Z.map_eq]
    let evalk : Matrix (Fin n) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin n) :=
      fun p ↦ p.1.toEuclideanLin p.2
    have hevalk : Measurable evalk := measurable_toEuclideanLin_comp measurable_fst measurable_snd
    have hae_pair : AEMeasurable (fun x ↦ (M k x, Z x)) P :=
      (h.measurable_M k).aemeasurable.prodMk h.law_Z.aemeasurable
    have hae_k : AEMeasurable (antitheticOmega M Z k) P := by
      have hf : antitheticOmega M Z k = evalk ∘ fun x ↦ (M k x, Z x) := by ext x i; rfl
      rw [hf]; exact hevalk.comp_aemeasurable hae_pair
    refine ⟨hae_k, ?_⟩
    let γ : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 (σ ^ 2 • 1)
    let μn : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian 0 (σ ^ 2 • 1)
    have hmap_eq : P.map (antitheticOmega M Z k) = ((P.map (M k)).prod γ).map evalk := by
      change P.map (evalk ∘ fun x ↦ (M k x, Z x)) = ((P.map (M k)).prod γ).map evalk
      rw [← AEMeasurable.map_map_of_aemeasurable hevalk.aemeasurable hae_pair, hprod_eq]
    rw [hmap_eq]
    ext s hs
    rw [Measure.map_apply hevalk hs, ← lintegral_indicator_one (hevalk hs),
      lintegral_prod _ (measurable_one.indicator (hevalk hs)).aemeasurable]
    have hinner (m : Matrix (Fin n) (Fin d) ℝ) :
        (∫⁻ z, (evalk ⁻¹' s).indicator 1 (m, z) ∂γ) = (γ.map m.toEuclideanLin) s := by
      have hm_meas : Measurable m.toEuclideanLin :=
        measurable_toEuclideanLin_comp measurable_const measurable_id
      rw [Measure.map_apply hm_meas hs, ← lintegral_indicator_one (hm_meas hs)]; rfl
    simp_rw [hinner]
    have hmeas_map :
        Measurable (fun m : Matrix (Fin n) (Fin d) ℝ ↦ (γ.map m.toEuclideanLin) s) := by
      have heval_s : (fun m : Matrix (Fin n) (Fin d) ℝ ↦ (γ.map m.toEuclideanLin) s) =
          fun m ↦ ∫⁻ z, (evalk ⁻¹' s).indicator 1 (m, z) ∂γ := by
        ext m; exact (hinner m).symm
      rw [heval_s]
      exact Measurable.lintegral_prod_right (measurable_one.indicator (hevalk hs))
    rw [lintegral_map hmeas_map (h.measurable_M k)]
    have hconst (x : Ω) : (γ.map (M k x).toEuclideanLin) s = μn s := by
      have hS : (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (sq_nonneg σ)
      have haff := TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) hS (M k x) 0
      simp only [map_zero, add_zero] at haff
      have hcov : M k x * (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) * (M k x)ᵀ = σ ^ 2 • 1 := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h.coisometry k x]
      rw [hcov] at haff
      rw [haff]
    simp_rw [hconst, lintegral_const, measure_univ, mul_one]
    rfl
  have hequi : ∀ ⦃k k' : Fin K⦄, k ≠ k' → ∀ i j : Fin n,
      cov[fun x ↦ antitheticOmega M Z k x i, fun x ↦ antitheticOmega M Z k' x j; P] =
        if i = j then -(1 / ((K : ℝ) - 1)) * σ ^ 2 else 0 := by
    have hmemLp (k : Fin K) (i : Fin n) : MemLp (fun x ↦ antitheticOmega M Z k x i) 2 P :=
      memLp_coord_antithetic (hmarg k).hasGaussianLaw.memLp_two i
    have hcoord_meas (a : Fin 2) (m : Fin n) :
        Measurable (fun y : Fin 2 → EuclideanSpace ℝ (Fin n) ↦ y a m) :=
      (EuclideanSpace.proj m).continuous.measurable.comp (measurable_pi_apply a)
    have hpair_cov (k₁ k₂ k₃ k₄ : Fin K) (h12 : k₁ ≠ k₂) (h34 : k₃ ≠ k₄) (i j : Fin n) :
        cov[fun x ↦ antitheticOmega M Z k₁ x i, fun x ↦ antitheticOmega M Z k₂ x j; P] =
          cov[fun x ↦ antitheticOmega M Z k₃ x i, fun x ↦ antitheticOmega M Z k₄ x j; P] := by
      let e₁ : Fin 2 → Fin K := ![k₁, k₂]
      let e₂ : Fin 2 → Fin K := ![k₃, k₄]
      have he1 : Function.Injective e₁ := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [e₁]
      have he2 : Function.Injective e₂ := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [e₂]
      have hmap_law := hexch.map_eq_of_injective (fun a ↦ (hmarg a).aemeasurable) he1 he2
      have hae1 : AEMeasurable (fun x a ↦ antitheticOmega M Z (e₁ a) x) P :=
        AEMeasurable.of_eval fun a ↦ (hmarg (e₁ a)).aemeasurable
      have hae2 : AEMeasurable (fun x a ↦ antitheticOmega M Z (e₂ a) x) P :=
        AEMeasurable.of_eval fun a ↦ (hmarg (e₂ a)).aemeasurable
      have hc1 : cov[fun x ↦ antitheticOmega M Z k₁ x i, fun x ↦ antitheticOmega M Z k₂ x j; P] =
          cov[fun y : Fin 2 → EuclideanSpace ℝ (Fin n) ↦ y 0 i,
            fun y ↦ y 1 j; P.map (fun x a ↦ antitheticOmega M Z (e₁ a) x)] := by
        rw [covariance_map (hcoord_meas 0 i).aestronglyMeasurable
          (hcoord_meas 1 j).aestronglyMeasurable hae1]; rfl
      have hc2 : cov[fun x ↦ antitheticOmega M Z k₃ x i, fun x ↦ antitheticOmega M Z k₄ x j; P] =
          cov[fun y : Fin 2 → EuclideanSpace ℝ (Fin n) ↦ y 0 i,
            fun y ↦ y 1 j; P.map (fun x a ↦ antitheticOmega M Z (e₂ a) x)] := by
        rw [covariance_map (hcoord_meas 0 i).aestronglyMeasurable
          (hcoord_meas 1 j).aestronglyMeasurable hae2]; rfl
      rw [hc1, hc2, hmap_law]
    have hself_cov (a : Fin K) (i j : Fin n) :
        cov[fun x ↦ antitheticOmega M Z a x i, fun x ↦ antitheticOmega M Z a x j; P] =
          if i = j then σ ^ 2 else 0 := by
      have hS : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (sq_nonneg σ)
      have hc : cov[fun x ↦ antitheticOmega M Z a x i, fun x ↦ antitheticOmega M Z a x j; P] =
          cov[fun z ↦ z i, fun z ↦ z j; multivariateGaussian 0 (σ ^ 2 • 1)] := by
        rw [← (hmarg a).map_eq, covariance_map (by fun_prop) (by fun_prop) (hmarg a).aemeasurable]
        rfl
      rw [hc, covariance_eval_multivariateGaussian hS]
      by_cases hij : i = j <;> simp [hij]
    intro k k' hkk i j
    have hsum0 : (fun x ↦ ∑ a : Fin K, antitheticOmega M Z a x i) = 0 := by
      ext x
      have hproj : (∑ a : Fin K, antitheticOmega M Z a x) i =
          ∑ a : Fin K, antitheticOmega M Z a x i :=
        map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) (fun a ↦ antitheticOmega M Z a x) Finset.univ
      rw [← hproj, sum_antitheticOmega_eq_zero h.sum_zero x]; rfl
    have hcov0 : cov[fun x ↦ ∑ a : Fin K, antitheticOmega M Z a x i,
        fun x ↦ ∑ b : Fin K, antitheticOmega M Z b x j; P] = 0 := by
      rw [hsum0, covariance_zero_left]
    rw [covariance_fun_sum_fun_sum (fun a ↦ hmemLp a i) (fun b ↦ hmemLp b j)] at hcov0
    let c : ℝ := cov[fun x ↦ antitheticOmega M Z k x i, fun x ↦ antitheticOmega M Z k' x j; P]
    have hinner (a : Fin K) :
        ∑ b : Fin K, cov[fun x ↦ antitheticOmega M Z a x i,
            fun x ↦ antitheticOmega M Z b x j; P] =
          (if i = j then σ ^ 2 else 0) + ((K : ℝ) - 1) * c := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), hself_cov a i j]
      have hrest : ∑ b ∈ Finset.univ.erase a,
          cov[fun x ↦ antitheticOmega M Z a x i, fun x ↦ antitheticOmega M Z b x j; P] =
          ∑ _b ∈ Finset.univ.erase a, c := Finset.sum_congr rfl fun b hb ↦
        hpair_cov a b k k' (Finset.ne_of_mem_erase hb).symm hkk i j
      rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ K from by omega), Nat.cast_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcov0
    have hK1_ne : (K : ℝ) - 1 ≠ 0 := hK1.ne'
    have hzero : (if i = j then σ ^ 2 else 0) + ((K : ℝ) - 1) * c = 0 :=
      (mul_eq_zero.mp hcov0).resolve_left hK
    dsimp only [c] at hzero
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte] at hzero ⊢
      field_simp [hK1_ne]
      linarith
    · simp only [hij, ↓reduceIte, zero_add] at hzero ⊢
      exact (mul_eq_zero.mp hzero).resolve_left hK1_ne
  exact
    { two_le_folds := h.two_le_folds
      sigma_pos := h.sigma_pos
      rho_mem := hrho
      indep_data := hindep_Y
      exchangeable := hexch
      marginal_gaussian := hmarg
      equicovariance := hequi }

private lemma isMatrixAntitheticScheme_of_prod {n d K : ℕ} {α : Type*}
    [MeasurableSpace α] [Finite α] [Nonempty α] [MeasurableSingletonClass α]
    (hK : 2 ≤ K) (hd : n ≤ d) {σ : ℝ} (hσ : 0 < σ)
    (μY : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μY]
    (M₀ : Fin K → α → Matrix (Fin n) (Fin d) ℝ)
    (act : Equiv.Perm (Fin K) → α ≃ α)
    (hact : ∀ π k a, M₀ (π k) a = M₀ k (act π a))
    (hcoiso : ∀ k a, M₀ k a * (M₀ k a)ᵀ = 1)
    (hsum : ∀ a, ∑ k : Fin K, M₀ k a = 0) :
    let μZ : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 (σ ^ 2 • 1)
    let P : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × α) :=
      μY.prod (μZ.prod (ProbabilityTheory.uniformOn Set.univ))
    IsMatrixAntitheticScheme P Prod.fst (fun x ↦ x.2.1) (fun k x ↦ M₀ k x.2.2) σ := by
  intro μZ P
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set α)) :=
    ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  have hindep_data :
      IndepFun (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × α ↦
          (x.2.1, fun k ↦ M₀ k x.2.2)) Prod.fst P := by
    let φ : EuclideanSpace ℝ (Fin d) × α →
        EuclideanSpace ℝ (Fin d) × (Fin K → Matrix (Fin n) (Fin d) ℝ) :=
      fun q ↦ (q.1, fun k ↦ M₀ k q.2)
    have hφ : Measurable φ := measurable_fst.prodMk
      (Measurable.of_eval fun k ↦ (measurable_of_countable (M₀ k)).comp measurable_snd)
    exact (indepFun_prod₀ measurable_id.aemeasurable measurable_id.aemeasurable).symm.comp
      hφ measurable_id
  have hindep_MZ :
      IndepFun (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × α ↦
          fun k ↦ M₀ k x.2.2) (fun x ↦ x.2.1) P := by
    let ψ : α → Fin K → Matrix (Fin n) (Fin d) ℝ := fun a k ↦ M₀ k a
    exact (indepFun_third_second_of_prod μY μZ (ProbabilityTheory.uniformOn Set.univ)).comp
      (measurable_of_countable ψ) measurable_id
  have hlaw_Z : HasLaw (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × α ↦ x.2.1)
      μZ P :=
    (measurePreserving_fst.comp measurePreserving_snd).hasLaw
  have hmeas_M (k : Fin K) :
      Measurable (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × α ↦ M₀ k x.2.2) :=
    (measurable_of_countable (M₀ k)).comp (measurable_snd.comp measurable_snd)
  have hexch : TauCeti.Probability.ExchangeableFamily P
      (fun k (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × α) ↦ M₀ k x.2.2) := by
    rw [exchangeableFamily_fin_iff_perm fun k ↦ (hmeas_M k).aemeasurable]
    intro π
    let T : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × α →
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) × α :=
      Prod.map id (Prod.map id (act π))
    have hT : Measurable T := measurable_id.prodMap
      (measurable_id.prodMap (measurable_of_countable (act π)))
    have hT_pres : P.map T = P := by
      dsimp only [P, T]
      rw [← Measure.map_prod_map _ _ measurable_id
          (measurable_id.prodMap (measurable_of_countable (act π))),
        Measure.map_id,
        ← Measure.map_prod_map _ _ measurable_id (measurable_of_countable (act π)),
        Measure.map_id, uniformOn_univ_map_equiv (act π)]
    have hcomp : (fun x (k : Fin K) ↦ M₀ (π k) x.2.2) =
        (fun x (k : Fin K) ↦ M₀ k x.2.2) ∘ T := by
      ext x k i j; simp [T, hact π k x.2.2]
    rw [hcomp, ← Measure.map_map (Measurable.of_eval hmeas_M) hT, hT_pres]
  exact
    { two_le_folds := hK, dim_le := hd, sigma_pos := hσ, indep_data := hindep_data,
      indep_matrices_Z := hindep_MZ, law_Z := hlaw_Z, measurable_M := hmeas_M,
      exchangeable_M := hexch, coisometry := fun k x ↦ hcoiso k x.2.2,
      sum_zero := fun x ↦ hsum x.2.2 }

end MatrixAntitheticScheme

/-! ### 3. Jointly Normal Antithetic Construction (Example 4.1) -/

section JointNormalExample

/-- Sample space `ℝⁿ × ℝ^{Kn} × S_K` for the jointly normal antithetic construction. -/
abbrev JointNormalSpace (n K : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (K * n)) × Equiv.Perm (Fin K)

/-- Scaled centering matrix `M^k ∈ ℝ^{n × (Kn)}` mapping stacked `(Z⁰,…,Z^{K-1})` to
`√(K / (K - 1)) (Z^k - K⁻¹ ∑ j, Z^j)`. -/
def centeringMatrix (n K : ℕ) (k : Fin K) : Matrix (Fin n) (Fin (K * n)) ℝ :=
  Matrix.of fun i col ↦
    let p := (finProdFinEquiv (m := K) (n := n)).symm col
    if i = p.2 then
      √((K : ℝ) / ((K : ℝ) - 1)) * ((if p.1 = k then 1 else 0) - (K : ℝ)⁻¹)
    else 0

/-- Unfolding lemma for `centeringMatrix`. -/
theorem centeringMatrix_def (n K : ℕ) (k : Fin K) :
    centeringMatrix n K k = Matrix.of fun i col ↦
      let p := (finProdFinEquiv (m := K) (n := n)).symm col
      if i = p.2 then
        √((K : ℝ) / ((K : ℝ) - 1)) * ((if p.1 = k then 1 else 0) - (K : ℝ)⁻¹)
      else 0 := by rfl

/-- Entrywise evaluation of `centeringMatrix`. -/
@[simp, grind =]
theorem centeringMatrix_apply (n K : ℕ) (k : Fin K) (i : Fin n) (col : Fin (K * n)) :
    centeringMatrix n K k i col =
      if i = ((finProdFinEquiv (m := K) (n := n)).symm col).2 then
        √((K : ℝ) / ((K : ℝ) - 1)) *
          ((if ((finProdFinEquiv (m := K) (n := n)).symm col).1 = k then 1 else 0) - (K : ℝ)⁻¹)
      else 0 := by rfl

private lemma centeringMatrix_mul_transpose_aux {n K : ℕ} (hK : 2 ≤ K) (k k' : Fin K) :
    centeringMatrix n K k * (centeringMatrix n K k')ᵀ =
      (if k = k' then (1 : ℝ) else -(1 / ((K : ℝ) - 1))) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hK1_pos : 0 < (K : ℝ) - 1 := by
    have hk : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have hK1_ne : (K : ℝ) - 1 ≠ 0 := hK1_pos.ne'
  let c : ℝ := √((K : ℝ) / ((K : ℝ) - 1))
  have hc_sq : c ^ 2 = (K : ℝ) / ((K : ℝ) - 1) :=
    Real.sq_sqrt (div_nonneg hK_pos.le hK1_pos.le)
  ext i₁ i₂
  rw [Matrix.mul_apply, ← (finProdFinEquiv (m := K) (n := n)).sum_comp]
  simp only [Matrix.transpose_apply, centeringMatrix_apply, Equiv.symm_apply_apply,
    Fintype.sum_prod_type]
  by_cases hi : i₁ = i₂
  · subst hi
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one]
    have hinner (j : Fin K) :
        ∑ i' : Fin n,
            (if i₁ = i' then c * ((if j = k then 1 else 0) - (K : ℝ)⁻¹) else 0) *
              (if i₁ = i' then c * ((if j = k' then 1 else 0) - (K : ℝ)⁻¹) else 0) =
          c ^ 2 * (((if j = k then (1 : ℝ) else 0) - (K : ℝ)⁻¹) *
            ((if j = k' then (1 : ℝ) else 0) - (K : ℝ)⁻¹)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
      have h0 : ∑ i' ∈ Finset.univ.erase i₁,
          (if i₁ = i' then c * ((if j = k then 1 else 0) - (K : ℝ)⁻¹) else 0) *
            (if i₁ = i' then c * ((if j = k' then 1 else 0) - (K : ℝ)⁻¹) else 0) = 0 :=
        Finset.sum_eq_zero fun i' hi' ↦ by simp [(Finset.ne_of_mem_erase hi').symm]
      rw [h0, add_zero]
      simp only [↓reduceIte]
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j, ← Finset.mul_sum]
    have hexpand :
        ∑ j : Fin K, ((if j = k then (1 : ℝ) else 0) - (K : ℝ)⁻¹) *
            ((if j = k' then (1 : ℝ) else 0) - (K : ℝ)⁻¹) =
          (if k = k' then 1 else 0) - (K : ℝ)⁻¹ := by
      have hprod :
          ∑ j : Fin K, ((if j = k then (1 : ℝ) else 0) - (K : ℝ)⁻¹) *
              ((if j = k' then (1 : ℝ) else 0) - (K : ℝ)⁻¹) =
            ∑ j : Fin K, ((if j = k ∧ j = k' then (1 : ℝ) else 0) -
              (K : ℝ)⁻¹ * (if j = k then 1 else 0) -
              (K : ℝ)⁻¹ * (if j = k' then 1 else 0) + (K : ℝ)⁻¹ ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hjk : j = k <;> by_cases hjk' : j = k' <;>
            simp only [hjk, hjk', ↓reduceIte, true_and, and_true, and_self] <;> ring
      rw [hprod]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hs1 : ∑ j : Fin K, (if j = k ∧ j = k' then (1 : ℝ) else 0) =
          if k = k' then 1 else 0 := by
        by_cases hkk' : k = k'
        · subst hkk'; simp [Finset.sum_ite_eq']
        · simp only [hkk', ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hjk : j = k <;> simp [hjk, hkk']
      have hs2 : ∑ j : Fin K, (if j = k then (1 : ℝ) else 0) = 1 := by simp [Finset.sum_ite_eq']
      have hs3 : ∑ j : Fin K, (if j = k' then (1 : ℝ) else 0) = 1 := by simp [Finset.sum_ite_eq']
      have hs4 : ∑ _j : Fin K, ((K : ℝ)⁻¹ ^ 2) = (K : ℝ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hK_ne]
      rw [hs1, hs2, hs3, hs4]
      ring
    rw [hexpand, hc_sq]
    by_cases hkk' : k = k' <;> simp only [hkk', ↓reduceIte] <;> field_simp [hK_ne, hK1_ne]; ring
  · simp only [hi, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_zero]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i' _ ↦ ?_
    by_cases hi1 : i₁ = i'
    · subst hi1; simp [Ne.symm hi]
    · simp [hi1]

/-- Product probability measure on `JointNormalSpace n K`. -/
def jointNormalMeasure (n K : ℕ) (σ : ℝ) : Measure (JointNormalSpace n K) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)).prod
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K * n))) (σ ^ 2 • 1)).prod
      (uniformPermMeasure K))

/-- Unfolding lemma for `jointNormalMeasure`. -/
theorem jointNormalMeasure_def (n K : ℕ) (σ : ℝ) :
    jointNormalMeasure n K σ =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)).prod
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K * n))) (σ ^ 2 • 1)).prod
          (uniformPermMeasure K)) := by rfl

/-- `jointNormalMeasure n K σ` is a probability measure. -/
theorem isProbabilityMeasure_jointNormalMeasure (n K : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (jointNormalMeasure n K σ) := by
  have : IsProbabilityMeasure (uniformPermMeasure K) := isProbabilityMeasure_uniformPermMeasure K
  rw [jointNormalMeasure_def]; infer_instance

/-- Data observation `Y(y, z, π) = y` on `JointNormalSpace n K`. -/
def jointNormalY (n K : ℕ) : JointNormalSpace n K → EuclideanSpace ℝ (Fin n) := Prod.fst

/-- Unfolding lemma for `jointNormalY`. -/
theorem jointNormalY_def (n K : ℕ) :
    jointNormalY n K = (Prod.fst : JointNormalSpace n K → EuclideanSpace ℝ (Fin n)) := by rfl

/-- Pointwise evaluation of `jointNormalY`. -/
@[simp, grind =]
theorem jointNormalY_apply (n K : ℕ) (x : JointNormalSpace n K) : jointNormalY n K x = x.1 := by rfl

/-- Measurability of `jointNormalY`. -/
@[fun_prop]
theorem measurable_jointNormalY (n K : ℕ) : Measurable (jointNormalY n K) := by
  rw [jointNormalY_def]; exact measurable_fst

/-- Ambient Gaussian vector `Z(y, z, π) = z` on `JointNormalSpace n K`. -/
def jointNormalZ (n K : ℕ) : JointNormalSpace n K → EuclideanSpace ℝ (Fin (K * n)) :=
  fun x ↦ x.2.1

/-- Unfolding lemma for `jointNormalZ`. -/
theorem jointNormalZ_def (n K : ℕ) :
    jointNormalZ n K = fun x : JointNormalSpace n K ↦ x.2.1 := by rfl

/-- Pointwise evaluation of `jointNormalZ`. -/
@[simp, grind =]
theorem jointNormalZ_apply (n K : ℕ) (x : JointNormalSpace n K) : jointNormalZ n K x = x.2.1 := by
  rfl

/-- Measurability of `jointNormalZ`. -/
@[fun_prop]
theorem measurable_jointNormalZ (n K : ℕ) : Measurable (jointNormalZ n K) := by
  rw [jointNormalZ_def]; exact measurable_fst.comp measurable_snd

/-- Random matrix family `M k (y, z, π) = centeringMatrix n K (π k)` on `JointNormalSpace n K`. -/
def jointNormalM (n K : ℕ) : Fin K → JointNormalSpace n K → Matrix (Fin n) (Fin (K * n)) ℝ :=
  fun k x ↦ centeringMatrix n K (x.2.2 k)

/-- Unfolding lemma for `jointNormalM`. -/
theorem jointNormalM_def (n K : ℕ) :
    jointNormalM n K = fun k (x : JointNormalSpace n K) ↦ centeringMatrix n K (x.2.2 k) := by rfl

/-- Pointwise evaluation of `jointNormalM`. -/
@[simp, grind =]
theorem jointNormalM_apply (n K : ℕ) (k : Fin K) (x : JointNormalSpace n K) :
    jointNormalM n K k x = centeringMatrix n K (x.2.2 k) := by rfl

/-- Measurability of `jointNormalM n K k`. -/
@[fun_prop]
theorem measurable_jointNormalM (n K : ℕ) (k : Fin K) : Measurable (jointNormalM n K k) := by
  rw [jointNormalM_def]
  exact (measurable_of_countable fun π : Equiv.Perm (Fin K) ↦ centeringMatrix n K (π k)).comp
    (measurable_snd.comp measurable_snd)

/-- For distinct folds `j ≠ k`, `M j x * (M k x)ᵀ = -(1 / (K - 1)) • 1` everywhere on
`JointNormalSpace n K`. -/
theorem jointNormalM_mul_transpose_eq {n K : ℕ} (hK : 2 ≤ K) {j k : Fin K} (hjk : j ≠ k)
    (x : JointNormalSpace n K) :
    jointNormalM n K j x * (jointNormalM n K k x)ᵀ = -(1 / ((K : ℝ) - 1)) • 1 := by
  have hne : x.2.2 j ≠ x.2.2 k := x.2.2.injective.ne hjk
  simpa [jointNormalM_apply, hne] using
    centeringMatrix_mul_transpose_aux (n := n) hK (x.2.2 j) (x.2.2 k)

/-- The jointly normal centering construction (`jointNormalM`, `jointNormalZ`, `jointNormalY`)
satisfies `IsMatrixAntitheticScheme`. -/
theorem isMatrixAntitheticScheme_jointNormal {n K : ℕ} (hK : 2 ≤ K) {σ : ℝ} (hσ : 0 < σ) :
    IsMatrixAntitheticScheme (jointNormalMeasure n K σ)
      (jointNormalY n K) (jointNormalZ n K) (jointNormalM n K) σ := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbase := isMatrixAntitheticScheme_of_prod hK (Nat.le_mul_of_pos_left n (by omega)) hσ
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1))
    (fun k (π : Equiv.Perm (Fin K)) ↦ centeringMatrix n K (π k))
    Equiv.mulRight
    (fun π k a ↦ by simp [Equiv.Perm.mul_apply])
    (fun k π ↦ by simpa using centeringMatrix_mul_transpose_aux (n := n) hK (π k) (π k))
    (fun π ↦ by
      ext i col
      rw [Matrix.sum_apply, Matrix.zero_apply]
      by_cases hi : i = ((finProdFinEquiv (m := K) (n := n)).symm col).2
      · simp only [centeringMatrix_apply, hi, ↓reduceIte, ← Finset.mul_sum]
        rw [Equiv.sum_comp π (fun j : Fin K ↦
          (if ((finProdFinEquiv (m := K) (n := n)).symm col).1 = j then (1 : ℝ) else 0) -
            (K : ℝ)⁻¹)]
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ hK_ne, sub_self, mul_zero]
      · refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp only [centeringMatrix_apply, hi, ↓reduceIte])
  simpa [jointNormalMeasure_def, uniformPermMeasure_def, jointNormalY_def, jointNormalZ_def,
    jointNormalM_def] using hbase

/-- Under `jointNormalMeasure n K σ`, the randomization family `(ω¹,…,ωᴷ)` generated by
`jointNormalM` and `jointNormalZ` is jointly Gaussian. -/
theorem hasGaussianLaw_jointNormalOmega (n K : ℕ) (σ : ℝ) :
    HasGaussianLaw (fun x k ↦ antitheticOmega (jointNormalM n K) (jointNormalZ n K) k x)
      (jointNormalMeasure n K σ) := by
  have : IsProbabilityMeasure (uniformPermMeasure K) := isProbabilityMeasure_uniformPermMeasure K
  let γ : Measure (EuclideanSpace ℝ (Fin (K * n))) := multivariateGaussian 0 (σ ^ 2 • 1)
  let g₀ : EuclideanSpace ℝ (Fin (K * n)) →L[ℝ] (Fin K → EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun z k ↦ (centeringMatrix n K k).toEuclideanLin z
      map_add' := fun z₁ z₂ ↦ by ext k i; simp
      map_smul' := fun c z ↦ by ext k i; simp
      cont := continuous_pi fun k ↦
        (centeringMatrix n K k).toEuclideanLin.continuous_of_finiteDimensional }
  let ω : JointNormalSpace n K → Fin K → EuclideanSpace ℝ (Fin n) :=
    fun x k ↦ antitheticOmega (jointNormalM n K) (jointNormalZ n K) k x
  let g : EuclideanSpace ℝ (Fin (K * n)) × Equiv.Perm (Fin K) →
      Fin K → EuclideanSpace ℝ (Fin n) :=
    fun q k ↦ (centeringMatrix n K (q.2 k)).toEuclideanLin q.1
  have hg_meas : Measurable g := by
    refine measurable_of_discrete_right fun π ↦ Measurable.of_eval fun k ↦ ?_
    exact (centeringMatrix n K (π k)).toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hω_eq : ω = g ∘ Prod.snd := by
    ext x k i
    simp [ω, g, antitheticOmega_apply, jointNormalM_apply, jointNormalZ_apply]
  have hmap_ω : (jointNormalMeasure n K σ).map ω = (γ.prod (uniformPermMeasure K)).map g := by
    rw [hω_eq, ← Measure.map_map hg_meas measurable_snd, jointNormalMeasure_def,
      (measurePreserving_snd : MeasurePreserving Prod.snd
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)).prod
          (γ.prod (uniformPermMeasure K)))
        (γ.prod (uniformPermMeasure K))).map_eq]
  have hmap_slice (π : Equiv.Perm (Fin K)) : γ.map (fun z ↦ g (z, π)) = γ.map g₀ := by
    let e_perm : Fin (K * n) ≃ Fin (K * n) :=
      (finProdFinEquiv (m := K) (n := n)).symm.trans
        ((Equiv.prodCongr π (Equiv.refl (Fin n))).trans (finProdFinEquiv (m := K) (n := n)))
    let P_perm : EuclideanSpace ℝ (Fin (K * n)) → EuclideanSpace ℝ (Fin (K * n)) :=
      fun z ↦ WithLp.toLp 2 fun col ↦ z (e_perm col)
    have hP_meas : Measurable P_perm :=
      (PiLp.continuous_toLp 2 (fun _ : Fin (K * n) ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun col ↦ (EuclideanSpace.proj (e_perm col)).continuous.measurable)
    have hP_law : γ.map P_perm = γ := by
      have hS : (σ ^ 2 • (1 : Matrix (Fin (K * n)) (Fin (K * n)) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (sq_nonneg σ)
      have hcomp := TauCeti.Probability.map_comp_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin (K * n))) hS e_perm
      convert hcomp using 2
      · ext col; simp
      · ext a b; simp [Matrix.submatrix_apply, Matrix.one_apply, e_perm.injective.eq_iff]
    have hg_comp : (fun z ↦ g (z, π)) = g₀ ∘ P_perm := by
      ext z k i
      simp only [g, g₀, P_perm, Function.comp_apply, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [← (finProdFinEquiv (m := K) (n := n)).sum_comp,
        ← (finProdFinEquiv (m := K) (n := n)).sum_comp]
      simp only [Fintype.sum_prod_type]
      have he_eq (j : Fin K) (i' : Fin n) :
          e_perm (finProdFinEquiv (m := K) (n := n) (j, i')) =
            finProdFinEquiv (m := K) (n := n) (π j, i') := by
        simp [e_perm]
      simp_rw [centeringMatrix_apply, Equiv.symm_apply_apply]
      rw [Finset.sum_comm]
      calc ∑ i' : Fin n, ∑ j : Fin K,
            (if i = i' then √((K : ℝ) / ((K : ℝ) - 1)) *
              ((if j = π k then 1 else 0) - (K : ℝ)⁻¹) else 0) *
              z (finProdFinEquiv (m := K) (n := n) (j, i'))
          = ∑ i' : Fin n, ∑ j : Fin K,
            (if i = i' then √((K : ℝ) / ((K : ℝ) - 1)) *
              ((if j = k then 1 else 0) - (K : ℝ)⁻¹) else 0) *
              z (e_perm (finProdFinEquiv (m := K) (n := n) (j, i'))) := by
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            rw [← Equiv.sum_comp π (fun j : Fin K ↦
              (if i = i' then √((K : ℝ) / ((K : ℝ) - 1)) *
                ((if j = π k then 1 else 0) - (K : ℝ)⁻¹) else 0) *
                z (finProdFinEquiv (m := K) (n := n) (j, i')))]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [π.injective.eq_iff, he_eq j i']
        _ = ∑ j : Fin K, ∑ i' : Fin n,
            (if i = i' then √((K : ℝ) / ((K : ℝ) - 1)) *
              ((if j = k then 1 else 0) - (K : ℝ)⁻¹) else 0) *
              z (e_perm (finProdFinEquiv (m := K) (n := n) (j, i'))) := Finset.sum_comm
    rw [hg_comp, ← Measure.map_map g₀.continuous.measurable hP_meas, hP_law]
  have hmap_eq : (jointNormalMeasure n K σ).map ω = γ.map g₀ := by
    rw [hmap_ω]
    ext s hs
    rw [Measure.map_apply hg_meas hs, ← lintegral_indicator_one (hg_meas hs),
      lintegral_prod_symm _ (measurable_one.indicator (hg_meas hs)).aemeasurable]
    have hslice (π : Equiv.Perm (Fin K)) :
        (∫⁻ z, (g ⁻¹' s).indicator 1 (z, π) ∂γ) = (γ.map g₀) s := by
      have hgπ : Measurable (fun z ↦ g (z, π)) :=
        hg_meas.comp (measurable_id.prodMk measurable_const)
      rw [← hmap_slice π, Measure.map_apply hgπ hs, ← lintegral_indicator_one (hgπ hs)]
      rfl
    simp_rw [hslice, lintegral_const, measure_univ, mul_one]
  have hG0 : IsGaussian (γ.map g₀) := by
    have h0 : HasGaussianLaw (id : EuclideanSpace ℝ (Fin (K * n)) → _) γ :=
      IsGaussian.hasGaussianLaw_id
    simpa [Function.comp_def] using (h0.map g₀).isGaussian_map
  have hG : IsGaussian ((jointNormalMeasure n K σ).map ω) := by rw [hmap_eq]; exact hG0
  have hae : AEMeasurable ω (jointNormalMeasure n K σ) := by
    rw [hω_eq]; exact (hg_meas.comp measurable_snd).aemeasurable
  exact hG.hasGaussianLaw hae

end JointNormalExample

/-! ### 4. Balanced Rademacher Construction (`K` Even, Example 4.2) -/

section BalancedRademacherExample

/-- Balanced sign vector `η ∈ {±1}^K` satisfying `∑ k, η k = 0`. -/
@[ext]
structure BalancedRademacher (K : ℕ) : Type where
  /-- Coordinate sign vector `η : Fin K → ℝ`. -/
  val : Fin K → ℝ
  /-- Each coordinate takes values in `{1, -1}`. -/
  sign_mem : ∀ k : Fin K, val k = 1 ∨ val k = -1
  /-- The coordinates sum to zero. -/
  sum_eq_zero : ∑ k : Fin K, val k = 0

/-- Equivalence between `BalancedRademacher K` and balanced `Bool`-valued sign vectors. -/
def balancedRademacherEquivBool (K : ℕ) :
    BalancedRademacher K ≃
      { b : Fin K → Bool // (∑ k : Fin K, if b k then (1 : ℤ) else -1) = 0 } where
  toFun η := ⟨fun k ↦ decide (η.val k = 1), by
    have hsum : ((∑ k : Fin K, if decide (η.val k = 1) then (1 : ℤ) else -1 : ℤ) : ℝ) = 0 := by
      push_cast
      have heq : ∑ k : Fin K, (if decide (η.val k = 1) then (1 : ℝ) else -1) =
          ∑ k : Fin K, η.val k := Finset.sum_congr rfl fun k _ ↦ by
        rcases η.sign_mem k with hk | hk <;> simp [hk]; norm_num
      rw [heq, η.sum_eq_zero]
    exact_mod_cast hsum⟩
  invFun b := ⟨fun k ↦ if b.1 k then 1 else -1, fun k ↦ by cases b.1 k <;> simp, by
    have hcast : ∑ k : Fin K, (if b.1 k then (1 : ℝ) else -1) =
        ((∑ k : Fin K, if b.1 k then (1 : ℤ) else -1 : ℤ) : ℝ) := by
      push_cast
      exact Finset.sum_congr rfl fun k _ ↦ by cases b.1 k <;> simp
    rw [hcast, b.2, Int.cast_zero]⟩
  left_inv η := by
    ext k; rcases η.sign_mem k with hk | hk <;> simp [hk]; norm_num
  right_inv b := by
    ext k; cases hk : b.1 k <;> simp [hk]; norm_num

/-- `BalancedRademacher K` is finite. -/
instance instFintypeBalancedRademacher (K : ℕ) : Fintype (BalancedRademacher K) :=
  Fintype.ofEquiv _ (balancedRademacherEquivBool K).symm

/-- Equality in `BalancedRademacher K` is decidable. -/
instance instDecidableEqBalancedRademacher (K : ℕ) : DecidableEq (BalancedRademacher K) :=
  (balancedRademacherEquivBool K).injective.decidableEq

/-- Discrete measurable space on `BalancedRademacher K`. -/
instance instMeasurableSpaceBalancedRademacher (K : ℕ) :
    MeasurableSpace (BalancedRademacher K) :=
  ⊤

/-- Every subset of `BalancedRademacher K` is measurable. -/
instance instDiscreteMeasurableSpaceBalancedRademacher (K : ℕ) :
    DiscreteMeasurableSpace (BalancedRademacher K) :=
  ⟨fun _ ↦ trivial⟩

/-- Singletons in `BalancedRademacher K` are measurable. -/
instance instMeasurableSingletonClassBalancedRademacher (K : ℕ) :
    MeasurableSingletonClass (BalancedRademacher K) :=
  ⟨fun _ ↦ trivial⟩

/-- Action of a permutation `π : Equiv.Perm (Fin K)` on `BalancedRademacher K`. -/
def BalancedRademacher.permute {K : ℕ} (π : Equiv.Perm (Fin K)) (η : BalancedRademacher K) :
    BalancedRademacher K where
  val k := η.val (π k)
  sign_mem k := η.sign_mem (π k)
  sum_eq_zero := (Equiv.sum_comp π η.val).trans η.sum_eq_zero

/-- Unfolding lemma for `BalancedRademacher.permute`. -/
theorem BalancedRademacher.permute_def {K : ℕ} (π : Equiv.Perm (Fin K))
    (η : BalancedRademacher K) :
    η.permute π = ⟨fun k ↦ η.val (π k), fun k ↦ η.sign_mem (π k),
      (Equiv.sum_comp π η.val).trans η.sum_eq_zero⟩ := by rfl

/-- Pointwise evaluation of `BalancedRademacher.permute`. -/
@[simp, grind =]
theorem BalancedRademacher.permute_apply {K : ℕ} (π : Equiv.Perm (Fin K))
    (η : BalancedRademacher K) (k : Fin K) :
    (η.permute π).val k = η.val (π k) := by rfl

private def balancedRademacherPermEquiv {K : ℕ} (π : Equiv.Perm (Fin K)) :
    BalancedRademacher K ≃ BalancedRademacher K where
  toFun := BalancedRademacher.permute π
  invFun := BalancedRademacher.permute π⁻¹
  left_inv η := by ext k; simp
  right_inv η := by ext k; simp

private lemma sum_alternating_even (m : ℕ) :
    ∑ k : Fin (2 * m), (if k.val % 2 = 0 then (1 : ℝ) else -1) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have heq : ∑ k : Fin (2 * m),
        (if (k.castSucc.castSucc : Fin (2 * m + 1 + 1)).val % 2 = 0 then (1 : ℝ) else -1) =
          0 := by
      simpa using ih
    have h1 : (Fin.castSucc (Fin.last (2 * m)) : Fin (2 * m + 1 + 1)).val % 2 = 0 := by
      simp [Nat.mul_mod_right]
    have h2 : (Fin.last (2 * m + 1) : Fin (2 * m + 1 + 1)).val % 2 = 1 := by simp [Nat.add_mod]
    rw [heq, zero_add, h1, h2]; norm_num

/-- Whenever `K` is even, `BalancedRademacher K` is nonempty (witnessed by alternating signs). -/
theorem nonempty_balancedRademacher_of_even {K : ℕ} (hK : Even K) :
    Nonempty (BalancedRademacher K) := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hK
  refine ⟨⟨fun k ↦ if k.val % 2 = 0 then 1 else -1, fun k ↦ ?_, sum_alternating_even m⟩⟩
  by_cases hk : k.val % 2 = 0 <;> simp [hk]

/-- Uniform finite probability measure on `BalancedRademacher K`. -/
def uniformBalancedRademacherMeasure (K : ℕ) : Measure (BalancedRademacher K) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Unfolding lemma for `uniformBalancedRademacherMeasure`. -/
theorem uniformBalancedRademacherMeasure_def (K : ℕ) :
    uniformBalancedRademacherMeasure K =
      ProbabilityTheory.uniformOn (Set.univ : Set (BalancedRademacher K)) := by rfl

/-- Sample space `ℝⁿ × ℝⁿ × BalancedRademacher K` for the balanced Rademacher construction. -/
abbrev RademacherSpace (n K : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × BalancedRademacher K

/-- Product probability measure on `RademacherSpace n K`. -/
def rademacherMeasure (n K : ℕ) (σ : ℝ) : Measure (RademacherSpace n K) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)).prod
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)).prod
      (uniformBalancedRademacherMeasure K))

/-- Unfolding lemma for `rademacherMeasure`. -/
theorem rademacherMeasure_def (n K : ℕ) (σ : ℝ) :
    rademacherMeasure n K σ =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)).prod
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1)).prod
          (uniformBalancedRademacherMeasure K)) := by rfl

/-- For even `K`, `rademacherMeasure n K σ` is a probability measure. -/
theorem isProbabilityMeasure_rademacherMeasure (n : ℕ) {K : ℕ} (hK : Even K) (σ : ℝ) :
    IsProbabilityMeasure (rademacherMeasure n K σ) := by
  have : Nonempty (BalancedRademacher K) := nonempty_balancedRademacher_of_even hK
  have : IsProbabilityMeasure (uniformBalancedRademacherMeasure K) := by
    rw [uniformBalancedRademacherMeasure_def]
    exact ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  rw [rademacherMeasure_def]; infer_instance

/-- Data observation `Y(y, z, η) = y` on `RademacherSpace n K`. -/
def rademacherY (n K : ℕ) : RademacherSpace n K → EuclideanSpace ℝ (Fin n) := Prod.fst

/-- Unfolding lemma for `rademacherY`. -/
theorem rademacherY_def (n K : ℕ) :
    rademacherY n K = (Prod.fst : RademacherSpace n K → EuclideanSpace ℝ (Fin n)) := by rfl

/-- Pointwise evaluation of `rademacherY`. -/
@[simp, grind =]
theorem rademacherY_apply (n K : ℕ) (x : RademacherSpace n K) : rademacherY n K x = x.1 := by rfl

/-- Measurability of `rademacherY`. -/
@[fun_prop]
theorem measurable_rademacherY (n K : ℕ) : Measurable (rademacherY n K) := by
  rw [rademacherY_def]; exact measurable_fst

/-- Ambient Gaussian vector `Z(y, z, η) = z` on `RademacherSpace n K`. -/
def rademacherZ (n K : ℕ) : RademacherSpace n K → EuclideanSpace ℝ (Fin n) := fun x ↦ x.2.1

/-- Unfolding lemma for `rademacherZ`. -/
theorem rademacherZ_def (n K : ℕ) :
    rademacherZ n K = fun x : RademacherSpace n K ↦ x.2.1 := by rfl

/-- Pointwise evaluation of `rademacherZ`. -/
@[simp, grind =]
theorem rademacherZ_apply (n K : ℕ) (x : RademacherSpace n K) :
    rademacherZ n K x = x.2.1 := by rfl

/-- Measurability of `rademacherZ`. -/
@[fun_prop]
theorem measurable_rademacherZ (n K : ℕ) : Measurable (rademacherZ n K) := by
  rw [rademacherZ_def]; exact measurable_fst.comp measurable_snd

/-- Rademacher matrix family `M k (y, z, η) = η.val k • 1` on `RademacherSpace n K`. -/
def rademacherM (n K : ℕ) : Fin K → RademacherSpace n K → Matrix (Fin n) (Fin n) ℝ :=
  fun k x ↦ x.2.2.val k • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Unfolding lemma for `rademacherM`. -/
theorem rademacherM_def (n K : ℕ) :
    rademacherM n K =
      fun k (x : RademacherSpace n K) ↦ x.2.2.val k • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Pointwise evaluation of `rademacherM`. -/
@[simp, grind =]
theorem rademacherM_apply (n K : ℕ) (k : Fin K) (x : RademacherSpace n K) :
    rademacherM n K k x = x.2.2.val k • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Measurability of `rademacherM n K k`. -/
@[fun_prop]
theorem measurable_rademacherM (n K : ℕ) (k : Fin K) : Measurable (rademacherM n K k) := by
  rw [rademacherM_def]
  exact (measurable_of_countable fun η : BalancedRademacher K ↦
    η.val k • (1 : Matrix (Fin n) (Fin n) ℝ)).comp (measurable_snd.comp measurable_snd)

/-- The balanced Rademacher construction (`rademacherM`, `rademacherZ`, `rademacherY`) satisfies
`IsMatrixAntitheticScheme` for every even `K ≥ 2` and `σ > 0`. -/
theorem isMatrixAntitheticScheme_rademacher {n K : ℕ} (hK2 : 2 ≤ K) (hKeven : Even K)
    {σ : ℝ} (hσ : 0 < σ) :
    IsMatrixAntitheticScheme (rademacherMeasure n K σ)
      (rademacherY n K) (rademacherZ n K) (rademacherM n K) σ := by
  have : Nonempty (BalancedRademacher K) := nonempty_balancedRademacher_of_even hKeven
  have hbase := isMatrixAntitheticScheme_of_prod hK2 le_rfl hσ
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • 1))
    (fun k (η : BalancedRademacher K) ↦ η.val k • (1 : Matrix (Fin n) (Fin n) ℝ))
    balancedRademacherPermEquiv (fun _ _ _ ↦ rfl)
    (fun k η ↦ by
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, smul_smul]
      rcases η.sign_mem k with hk | hk <;> simp [hk])
    (fun η ↦ by simp [← Finset.sum_smul, η.sum_eq_zero])
  simpa [rademacherMeasure_def, uniformBalancedRademacherMeasure_def, rademacherY_def,
    rademacherZ_def, rademacherM_def] using hbase

private lemma sum_witness_nonnormal_rademacher {K : ℕ} (hK4 : 4 ≤ K) (hKeven : Even K) :
    ∑ k : Fin K, (if k.val < 4 then (if k.val < 2 then (1 : ℝ) else -1)
      else (if k.val % 2 = 0 then 1 else -1)) = 0 := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp hKeven
  have hm2 : 2 ≤ m := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm2
  let f : ℕ → ℝ := fun j ↦
    if j < 4 then (if j < 2 then 1 else -1) else (if j % 2 = 0 then 1 else -1)
  have hfin : (∑ k : Fin (2 * (r + 2)), f k.val) = ∑ j ∈ Finset.range (2 * (r + 2)), f j :=
    Fin.sum_univ_eq_sum_range f (2 * (r + 2))
  change (∑ k : Fin (2 * (r + 2)), f k.val) = 0
  rw [hfin, show 2 * (r + 2) = 4 + 2 * r by ring, Finset.sum_range_add]
  have hhead : ∑ j ∈ Finset.range 4, f j = 0 := by norm_num [Finset.sum_range_succ, f]
  have htail : ∑ j ∈ Finset.range (2 * r), f (4 + j) = 0 := by
    have hsub : ∀ j, f (4 + j) = if j % 2 = 0 then (1 : ℝ) else -1 := by
      intro j; dsimp only [f]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), show (4 + j) % 2 = j % 2 by omega]
    simp_rw [hsub, ← Fin.sum_univ_eq_sum_range]
    exact sum_alternating_even r
  rw [hhead, htail, add_zero]

/-- Sharpness distinguishing the balanced Rademacher scheme from the jointly normal scheme: for
even `K ≥ 4` and `n > 0`, there is a balanced sign atom `η₀` whose cylinder event has strictly
positive probability and satisfies `M⁰ (M¹)ᵀ = 1 ≠ -(1 / (K - 1)) • 1`. -/
theorem rademacher_nonnormal_sharpness {n K : ℕ} (hn : 0 < n) (hK4 : 4 ≤ K) (hKeven : Even K)
    (σ : ℝ) :
    ∃ η₀ : BalancedRademacher K,
      0 < rademacherMeasure n K σ { p | p.2.2 = η₀ } ∧
      ∀ y z,
        rademacherM n K ⟨0, by omega⟩ (y, z, η₀) *
            (rademacherM n K ⟨1, by omega⟩ (y, z, η₀))ᵀ = 1 ∧
          rademacherM n K ⟨0, by omega⟩ (y, z, η₀) *
            (rademacherM n K ⟨1, by omega⟩ (y, z, η₀))ᵀ ≠
              -(1 / ((K : ℝ) - 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let η₀ : BalancedRademacher K :=
    { val := fun k ↦
        if k.val < 4 then (if k.val < 2 then 1 else -1)
        else (if k.val % 2 = 0 then 1 else -1)
      sign_mem := fun k ↦ by
        by_cases h4 : k.val < 4
        · by_cases h2 : k.val < 2 <;> simp [h4, h2]
        · by_cases h2 : k.val % 2 = 0 <;> simp [h4, h2]
      sum_eq_zero := sum_witness_nonnormal_rademacher hK4 hKeven }
  refine ⟨η₀, ?_, fun y z ↦ ?_⟩
  · have hpos_atom : 0 < uniformBalancedRademacherMeasure K {η₀} := by
      rw [uniformBalancedRademacherMeasure_def, ProbabilityTheory.uniformOn_univ,
        Measure.count_singleton, ENNReal.div_pos_iff]
      exact ⟨one_ne_zero, ENNReal.natCast_ne_top _⟩
    have hpre : { p : RademacherSpace n K | p.2.2 = η₀ } =
        (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
          ((Set.univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
            ({η₀} : Set (BalancedRademacher K))) := by
      ext p; simp
    rw [rademacherMeasure_def, hpre, Measure.prod_prod, Measure.prod_prod, measure_univ,
      one_mul, one_mul]
    exact hpos_atom
  · have h0 : η₀.val ⟨0, by omega⟩ = 1 := by simp [η₀]
    have h1 : η₀.val ⟨1, by omega⟩ = 1 := by simp [η₀]
    have hmul : rademacherM n K ⟨0, by omega⟩ (y, z, η₀) *
        (rademacherM n K ⟨1, by omega⟩ (y, z, η₀))ᵀ = 1 := by
      simp [rademacherM_apply, h0, h1]
    refine ⟨hmul, ?_⟩
    rw [hmul]
    intro heq
    have hent := congr_fun (congr_fun heq ⟨0, hn⟩) ⟨0, hn⟩
    simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at hent
    have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
      have hk : (4 : ℝ) ≤ K := by exact_mod_cast hK4
      linarith
    have hneg : -(1 / ((K : ℝ) - 1)) ≤ 0 := by linarith [div_nonneg zero_le_one hK1.le]
    linarith

end BalancedRademacherExample

/-! ### 5. Cyclic Block-Rotation Construction (`n = 2 * m` Even, Example 4.3) -/

section CyclicRotationExample

/-- Planar `2 × 2` counterclockwise rotation matrix through angle `θ`. -/
def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
    else (if j = 0 then Real.sin θ else Real.cos θ)

/-- Unfolding lemma for `rot2`. -/
theorem rot2_def (θ : ℝ) :
    rot2 θ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ) := by rfl

/-- Entrywise evaluation of `rot2`. -/
@[simp, grind =]
theorem rot2_apply (θ : ℝ) (i j : Fin 2) :
    rot2 θ i j =
      if i = 0 then (if j = 0 then Real.cos θ else -Real.sin θ)
      else (if j = 0 then Real.sin θ else Real.cos θ) := by rfl

/-- Rotation by `0` is the `2 × 2` identity matrix. -/
theorem rot2_zero : rot2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The transpose of `rot2 θ` is `rot2 (-θ)`. -/
theorem rot2_transpose (θ : ℝ) : (rot2 θ)ᵀ = rot2 (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Matrix multiplication of planar rotations adds their angles. -/
theorem rot2_mul_rot2 (θ φ : ℝ) : rot2 θ * rot2 φ = rot2 (θ + φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Integer powers of `rot2 θ` multiply the angle. -/
theorem rot2_pow (θ : ℝ) (k : ℕ) : rot2 θ ^ k = rot2 (k * θ) := by
  induction k with
  | zero => simp [rot2_zero]
  | succ k ih => rw [pow_succ, ih, rot2_mul_rot2]; congr 1; push_cast; ring

/-- Every `rot2 θ` is orthogonal: `rot2 θ * (rot2 θ)ᵀ = 1`. -/
theorem rot2_mul_transpose_eq_one (θ : ℝ) : rot2 θ * (rot2 θ)ᵀ = 1 := by
  rw [rot2_transpose, rot2_mul_rot2, add_neg_cancel, rot2_zero]

/-- For `K ≥ 2`, the `K` powers of the primitive `2π / K` rotation sum to zero. -/
theorem sum_rot2_pow_two_pi_div_eq_zero {K : ℕ} (hK : 2 ≤ K) :
    ∑ j : Fin K, rot2 (2 * Real.pi / K) ^ j.val = 0 := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  let θ : ℝ := 2 * Real.pi / K
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hζ_pow : ζ ^ K = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (K : ℂ) * ((θ : ℂ) * Complex.I) = (2 * Real.pi * Complex.I : ℂ) := by
      dsimp only [θ]; push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : K ≠ 0)]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, sub_zero, zero_mul] at him
    have hm_eq : (1 : ℝ) / K = m := by
      have hre_div : θ = m * (2 * Real.pi) := by simpa [Complex.mul_im] using him
      dsimp only [θ] at hre_div
      field_simp [hK_pos.ne'] at hre_div ⊢
      nlinarith [Real.pi_pos]
    have hm_int0 : (0 : ℤ) < m := by
      exact_mod_cast (by rw [← hm_eq]; exact div_pos one_pos hK_pos : (0 : ℝ) < m)
    have hm_int1 : m < (1 : ℤ) := by
      exact_mod_cast (by
        rw [← hm_eq, div_lt_one hK_pos]; exact_mod_cast (by omega : 1 < K) : (m : ℝ) < 1)
    omega
  have hgeom : ∑ j ∈ Finset.range K, ζ ^ j = 0 := by
    have hmul := geom_sum_mul ζ K
    rw [hζ_pow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)
  have hcos_sum : ∑ j : Fin K, Real.cos (j.val * θ) = 0 := by
    have hre := congrArg Complex.re hgeom
    rw [Complex.zero_re, Complex.re_sum, ← Fin.sum_univ_eq_sum_range] at hre
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hre
    rw [← Complex.exp_nat_mul]
    have harg : (j.val : ℂ) * ((θ : ℂ) * Complex.I) = ((j.val * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hsin_sum : ∑ j : Fin K, Real.sin (j.val * θ) = 0 := by
    have him := congrArg Complex.im hgeom
    rw [Complex.zero_im, Complex.im_sum, ← Fin.sum_univ_eq_sum_range] at him
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans him
    rw [← Complex.exp_nat_mul]
    have harg : (j.val : ℂ) * ((θ : ℂ) * Complex.I) = ((j.val * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_im]
  ext a b
  simp only [Matrix.sum_apply, Matrix.zero_apply, rot2_pow]
  fin_cases a <;> fin_cases b
  · simpa [rot2_apply] using hcos_sum
  · simpa [rot2_apply, Finset.sum_neg_distrib] using hsin_sum
  · simpa [rot2_apply] using hsin_sum
  · simpa [rot2_apply] using hcos_sum

/-- Block-diagonal matrix on `Fin (2 * m)` repeating a `2 × 2` block `m` times via
`finProdFinEquiv : Fin 2 × Fin m ≃ Fin (2 * m)`. -/
def blockDiag2 (m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.reindexRingEquiv ℝ (finProdFinEquiv (m := 2) (n := m))
    (Matrix.blockDiagonal fun _ : Fin m ↦ B)

/-- Unfolding lemma for `blockDiag2`. -/
theorem blockDiag2_def (m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiag2 m B =
      Matrix.reindexRingEquiv ℝ (finProdFinEquiv (m := 2) (n := m))
        (Matrix.blockDiagonal fun _ : Fin m ↦ B) := by rfl

/-- Entrywise evaluation of `blockDiag2`. -/
@[simp, grind =]
theorem blockDiag2_apply (m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin (2 * m)) :
    blockDiag2 m B i j =
      if ((finProdFinEquiv (m := 2) (n := m)).symm i).2 =
          ((finProdFinEquiv (m := 2) (n := m)).symm j).2 then
        B ((finProdFinEquiv (m := 2) (n := m)).symm i).1
          ((finProdFinEquiv (m := 2) (n := m)).symm j).1
      else 0 := by
  rw [blockDiag2_def]
  simp [Matrix.reindexRingEquiv, Matrix.reindex_apply, Matrix.blockDiagonal_apply]

/-- `blockDiag2 m 0 = 0`. -/
theorem blockDiag2_zero (m : ℕ) : blockDiag2 m (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  ext i j; simp

/-- `blockDiag2 m 1 = 1`. -/
theorem blockDiag2_one (m : ℕ) : blockDiag2 m (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  rw [blockDiag2_def]
  have h1 : (Matrix.blockDiagonal fun _ : Fin m ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 :=
    Matrix.blockDiagonal_one
  rw [h1, map_one]

/-- `(blockDiag2 m B)ᵀ = blockDiag2 m Bᵀ`. -/
theorem blockDiag2_transpose (m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (blockDiag2 m B)ᵀ = blockDiag2 m Bᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, blockDiag2_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- `blockDiag2 m (B₁ * B₂) = blockDiag2 m B₁ * blockDiag2 m B₂`. -/
theorem blockDiag2_mul (m : ℕ) (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    blockDiag2 m (B₁ * B₂) = blockDiag2 m B₁ * blockDiag2 m B₂ := by
  rw [blockDiag2_def, blockDiag2_def, blockDiag2_def, ← map_mul]
  congr 1
  exact Matrix.blockDiagonal_mul (fun _ : Fin m ↦ B₁) (fun _ : Fin m ↦ B₂)

/-- `blockDiag2 m (B ^ j) = blockDiag2 m B ^ j`. -/
theorem blockDiag2_pow (m : ℕ) (B : Matrix (Fin 2) (Fin 2) ℝ) (j : ℕ) :
    blockDiag2 m (B ^ j) = blockDiag2 m B ^ j := by
  induction j with
  | zero => simp [blockDiag2_one]
  | succ j ih => rw [pow_succ, pow_succ, blockDiag2_mul, ih]

/-- `blockDiag2 m` commutes with finite sums. -/
theorem blockDiag2_sum (m : ℕ) {ι : Type*} (s : Finset ι)
    (B : ι → Matrix (Fin 2) (Fin 2) ℝ) :
    ∑ j ∈ s, blockDiag2 m (B j) = blockDiag2 m (∑ j ∈ s, B j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [blockDiag2_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
    ext i j
    simp only [Matrix.add_apply, blockDiag2_apply]
    split_ifs <;> simp

/-- Block-diagonal cyclic rotation matrix `R = B^{⊕ m}` on `ℝ^{2m}` with angle `2π / K`. -/
def cyclicRotMatrix (m K : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  blockDiag2 m (rot2 (2 * Real.pi / K))

/-- Unfolding lemma for `cyclicRotMatrix`. -/
theorem cyclicRotMatrix_def (m K : ℕ) :
    cyclicRotMatrix m K = blockDiag2 m (rot2 (2 * Real.pi / K)) := by rfl

/-- Entrywise evaluation of `cyclicRotMatrix`. -/
@[simp, grind =]
theorem cyclicRotMatrix_apply (m K : ℕ) (i j : Fin (2 * m)) :
    cyclicRotMatrix m K i j =
      if ((finProdFinEquiv (m := 2) (n := m)).symm i).2 =
          ((finProdFinEquiv (m := 2) (n := m)).symm j).2 then
        rot2 (2 * Real.pi / K) ((finProdFinEquiv (m := 2) (n := m)).symm i).1
          ((finProdFinEquiv (m := 2) (n := m)).symm j).1
      else 0 := by
  rw [cyclicRotMatrix_def, blockDiag2_apply]

/-- Every power of `cyclicRotMatrix m K` is orthogonal. -/
theorem cyclicRotMatrix_pow_mul_transpose_eq_one (m K j : ℕ) :
    cyclicRotMatrix m K ^ j * (cyclicRotMatrix m K ^ j)ᵀ = 1 := by
  rw [cyclicRotMatrix_def, ← blockDiag2_pow, blockDiag2_transpose, ← blockDiag2_mul,
    rot2_pow, rot2_mul_transpose_eq_one, blockDiag2_one]

/-- For `K ≥ 2`, the powers `0, …, K-1` of `cyclicRotMatrix m K` sum to zero. -/
theorem sum_cyclicRotMatrix_pow_eq_zero (m : ℕ) {K : ℕ} (hK : 2 ≤ K) :
    ∑ j : Fin K, cyclicRotMatrix m K ^ j.val = 0 := by
  simp_rw [cyclicRotMatrix_def, ← blockDiag2_pow]
  rw [blockDiag2_sum, sum_rot2_pow_two_pi_div_eq_zero hK, blockDiag2_zero]

/-- Sample space `ℝ^{2m} × ℝ^{2m} × S_K` for the cyclic rotation construction. -/
abbrev RotationSpace (m K : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin (2 * m)) × Equiv.Perm (Fin K)

/-- Product probability measure on `RotationSpace m K`. -/
def rotationMeasure (m K : ℕ) (σ : ℝ) : Measure (RotationSpace m K) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (2 * m))) (σ ^ 2 • 1)).prod
    ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin (2 * m))) (σ ^ 2 • 1)).prod
      (uniformPermMeasure K))

/-- Unfolding lemma for `rotationMeasure`. -/
theorem rotationMeasure_def (m K : ℕ) (σ : ℝ) :
    rotationMeasure m K σ =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (2 * m))) (σ ^ 2 • 1)).prod
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin (2 * m))) (σ ^ 2 • 1)).prod
          (uniformPermMeasure K)) := by rfl

/-- `rotationMeasure m K σ` is a probability measure. -/
theorem isProbabilityMeasure_rotationMeasure (m K : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (rotationMeasure m K σ) := by
  have : IsProbabilityMeasure (uniformPermMeasure K) := isProbabilityMeasure_uniformPermMeasure K
  rw [rotationMeasure_def]; infer_instance

/-- Data observation `Y(y, z, π) = y` on `RotationSpace m K`. -/
def rotationY (m K : ℕ) : RotationSpace m K → EuclideanSpace ℝ (Fin (2 * m)) := Prod.fst

/-- Unfolding lemma for `rotationY`. -/
theorem rotationY_def (m K : ℕ) :
    rotationY m K = (Prod.fst : RotationSpace m K → EuclideanSpace ℝ (Fin (2 * m))) := by rfl

/-- Pointwise evaluation of `rotationY`. -/
@[simp, grind =]
theorem rotationY_apply (m K : ℕ) (x : RotationSpace m K) : rotationY m K x = x.1 := by rfl

/-- Measurability of `rotationY`. -/
@[fun_prop]
theorem measurable_rotationY (m K : ℕ) : Measurable (rotationY m K) := by
  rw [rotationY_def]; exact measurable_fst

/-- Ambient Gaussian vector `Z(y, z, π) = z` on `RotationSpace m K`. -/
def rotationZ (m K : ℕ) : RotationSpace m K → EuclideanSpace ℝ (Fin (2 * m)) := fun x ↦ x.2.1

/-- Unfolding lemma for `rotationZ`. -/
theorem rotationZ_def (m K : ℕ) :
    rotationZ m K = fun x : RotationSpace m K ↦ x.2.1 := by rfl

/-- Pointwise evaluation of `rotationZ`. -/
@[simp, grind =]
theorem rotationZ_apply (m K : ℕ) (x : RotationSpace m K) : rotationZ m K x = x.2.1 := by rfl

/-- Measurability of `rotationZ`. -/
@[fun_prop]
theorem measurable_rotationZ (m K : ℕ) : Measurable (rotationZ m K) := by
  rw [rotationZ_def]; exact measurable_fst.comp measurable_snd

/-- Cyclic rotation matrix family `M k (y, z, π) = (cyclicRotMatrix m K) ^ (π k).val` on
`RotationSpace m K`. -/
def rotationM (m K : ℕ) :
    Fin K → RotationSpace m K → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  fun k x ↦ cyclicRotMatrix m K ^ (x.2.2 k).val

/-- Unfolding lemma for `rotationM`. -/
theorem rotationM_def (m K : ℕ) :
    rotationM m K =
      fun k (x : RotationSpace m K) ↦ cyclicRotMatrix m K ^ (x.2.2 k).val := by rfl

/-- Pointwise evaluation of `rotationM`. -/
@[simp, grind =]
theorem rotationM_apply (m K : ℕ) (k : Fin K) (x : RotationSpace m K) :
    rotationM m K k x = cyclicRotMatrix m K ^ (x.2.2 k).val := by rfl

/-- Measurability of `rotationM m K k`. -/
@[fun_prop]
theorem measurable_rotationM (m K : ℕ) (k : Fin K) : Measurable (rotationM m K k) := by
  rw [rotationM_def]
  exact (measurable_of_countable fun π : Equiv.Perm (Fin K) ↦
    cyclicRotMatrix m K ^ (π k).val).comp (measurable_snd.comp measurable_snd)

/-- The cyclic rotation construction (`rotationM`, `rotationZ`, `rotationY`) satisfies
`IsMatrixAntitheticScheme` for every `m`, `K ≥ 2`, and `σ > 0`. -/
theorem isMatrixAntitheticScheme_rotation {m K : ℕ} (hK : 2 ≤ K) {σ : ℝ} (hσ : 0 < σ) :
    IsMatrixAntitheticScheme (rotationMeasure m K σ)
      (rotationY m K) (rotationZ m K) (rotationM m K) σ := by
  have hbase := isMatrixAntitheticScheme_of_prod hK le_rfl hσ
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (2 * m))) (σ ^ 2 • 1))
    (fun k (π : Equiv.Perm (Fin K)) ↦ cyclicRotMatrix m K ^ (π k).val)
    Equiv.mulRight (fun π k a ↦ by simp [Equiv.Perm.mul_apply])
    (fun k π ↦ cyclicRotMatrix_pow_mul_transpose_eq_one m K (π k).val)
    (fun π ↦ by
      rw [Equiv.sum_comp π (fun j : Fin K ↦ cyclicRotMatrix m K ^ j.val)]
      exact sum_cyclicRotMatrix_pow_eq_zero m hK)
  simpa [rotationMeasure_def, uniformPermMeasure_def, rotationY_def, rotationZ_def,
    rotationM_def] using hbase

end CyclicRotationExample

end Papers.arxiv_2608_08089
