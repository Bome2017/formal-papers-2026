module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "The
   Liouville property for entire local minimizers from the space $BV_{\mathrm{loc}}(\R^2,\R^N)$
   of variational integrals with linear growth", arXiv:2610.14321,
   https://arxiv.org/abs/2610.14321. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.14321/README.md.
-/

public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2610_14321.Functional
public import Papers.arxiv_2610_14321.Integrand
public import Papers.arxiv_2610_14321.MeasureHelpers

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# First Variation Identities for Entire Local Minimizers in `BV_loc(ℝ², ℝᴺ)`

This module develops the tensor outer product, the scalar-cutoff product rule in `BV_loc(ℝ², ℝᴺ)`,
exact Lebesgue decompositions for scalar-cutoff variations, and the Euler–Lagrange first-variation
identities for entire local minimizers of `relaxedEnergy f`.

## Main declarations

- `outerProd`: tensor outer product `a ⊗ b ∈ ℝ^{2 × N}` of `a ∈ ℝ²` and `b ∈ ℝᴺ`.
- `scalarGrad`: coordinate gradient vector field `(∇η(x))_j = lineDeriv ℝ η x e_j`.
- `gradMatrix`: classical Jacobian matrix `(∇u(x))_{j, k} = fderiv ℝ u x e_j k`.
- `hasDistributionalDeriv_smul_cutoff`: distributional gradient of `η u` for `η ∈ C₀¹(Ω)` and
  `u ∈ BV(Ω; ℝᴺ)`.
- `relaxedEnergy_withDensity_nonneg_eq`: exact evaluation of `relaxedEnergy f Ω v` under
  nonnegative scalar-weight singular perturbations.
- `firstVariation_eq_zero`: first-variation identity for an entire local minimizer under scalar
  cutoff variations `u + ε η u`.
- `firstVariation_sq_eq_zero`: squared-cutoff first-variation identity on bounded open domains `Ω`.

## Source correspondence

- Equations `(2.1)`–`(2.2)` of Bildhauer–Fuchs (`arXiv:2610.14321`, Section 2): first-variation
  and squared-cutoff identities for entire local minimizers.
- Equations `(2.7)`–`(2.11)` of Bildhauer–Fuchs (`arXiv:2610.14321`, Section 2): general
  variational derivative identities for scalar-weighted singular perturbations.
-/

open scoped Topology MeasureTheory TopologicalSpace
open MeasureTheory Filter TopologicalSpace

noncomputable section

@[expose] public section

namespace Papers.arxiv_2610_14321

/-! ### 1. Outer Product, Scalar Gradient, and Smooth Jacobian Matrix -/

section OuterProduct

/-- Tensor outer product `a ⊗ b` of `a : EuclideanSpace ℝ (Fin 2)` and
`b : EuclideanSpace ℝ (Fin N)`, represented as a `(2 × N)` matrix with entries
`(outerProd a b) j k = a j * b k`. -/
noncomputable def outerProd {N : ℕ}
    (a : EuclideanSpace ℝ (Fin 2)) (b : EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin 2) (Fin N) ℝ :=
  Matrix.of fun j k ↦ a j * b k

/-- Definitional equality expanding `outerProd a b`. -/
theorem outerProd_def {N : ℕ} (a : EuclideanSpace ℝ (Fin 2)) (b : EuclideanSpace ℝ (Fin N)) :
    outerProd a b = Matrix.of fun j k ↦ a j * b k := rfl

/-- Entrywise evaluation of `outerProd a b`. -/
@[simp, grind =]
theorem outerProd_apply {N : ℕ} (a : EuclideanSpace ℝ (Fin 2)) (b : EuclideanSpace ℝ (Fin N))
    (j : Fin 2) (k : Fin N) :
    outerProd a b j k = a j * b k := rfl

@[simp]
theorem outerProd_zero_left {N : ℕ} (b : EuclideanSpace ℝ (Fin N)) :
    outerProd (0 : EuclideanSpace ℝ (Fin 2)) b = 0 := by
  ext j k; simp

@[simp]
theorem outerProd_zero_right {N : ℕ} (a : EuclideanSpace ℝ (Fin 2)) :
    outerProd a (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  ext j k; simp

@[simp]
theorem outerProd_add_left {N : ℕ} (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (b : EuclideanSpace ℝ (Fin N)) :
    outerProd (a₁ + a₂) b = outerProd a₁ b + outerProd a₂ b := by
  ext j k; simp [add_mul]

@[simp]
theorem outerProd_add_right {N : ℕ} (a : EuclideanSpace ℝ (Fin 2))
    (b₁ b₂ : EuclideanSpace ℝ (Fin N)) :
    outerProd a (b₁ + b₂) = outerProd a b₁ + outerProd a b₂ := by
  ext j k; simp [mul_add]

@[simp]
theorem outerProd_sub_left {N : ℕ} (a₁ a₂ : EuclideanSpace ℝ (Fin 2))
    (b : EuclideanSpace ℝ (Fin N)) :
    outerProd (a₁ - a₂) b = outerProd a₁ b - outerProd a₂ b := by
  ext j k; simp [sub_mul]

@[simp]
theorem outerProd_sub_right {N : ℕ} (a : EuclideanSpace ℝ (Fin 2))
    (b₁ b₂ : EuclideanSpace ℝ (Fin N)) :
    outerProd a (b₁ - b₂) = outerProd a b₁ - outerProd a b₂ := by
  ext j k; simp [mul_sub]

@[simp]
theorem outerProd_smul_left {N : ℕ} (c : ℝ) (a : EuclideanSpace ℝ (Fin 2))
    (b : EuclideanSpace ℝ (Fin N)) :
    outerProd (c • a) b = c • outerProd a b := by
  ext j k; simp [mul_assoc]

@[simp]
theorem outerProd_smul_right {N : ℕ} (c : ℝ) (a : EuclideanSpace ℝ (Fin 2))
    (b : EuclideanSpace ℝ (Fin N)) :
    outerProd a (c • b) = c • outerProd a b := by
  ext j k; simp [mul_left_comm]

/-- Pointwise norm bound `‖outerProd a b‖ ≤ √2 * ‖a‖ * ‖b‖`. -/
theorem norm_outerProd_le {N : ℕ} (a : EuclideanSpace ℝ (Fin 2))
    (b : EuclideanSpace ℝ (Fin N)) :
    ‖outerProd a b‖ ≤ Real.sqrt 2 * ‖a‖ * ‖b‖ := by
  have hsq : ‖outerProd a b‖ ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [outerProd_apply, norm_mul, mul_pow]
  have hnorm : ‖outerProd a b‖ = ‖a‖ * ‖b‖ := by
    have h1 := congrArg Real.sqrt hsq
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (norm_nonneg a)
      (norm_nonneg b))] using h1
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc ‖outerProd a b‖
      = 1 * (‖a‖ * ‖b‖) := by rw [hnorm, one_mul]
    _ ≤ Real.sqrt 2 * (‖a‖ * ‖b‖) :=
        mul_le_mul_of_nonneg_right hsqrt (mul_nonneg (norm_nonneg a) (norm_nonneg b))
    _ = Real.sqrt 2 * ‖a‖ * ‖b‖ := (mul_assoc _ _ _).symm

/-- Continuity of `outerProd`. -/
@[continuity]
theorem continuous_outerProd {N : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin N) ↦
      outerProd p.1 p.2) :=
  continuous_pi_iff.2 fun j ↦ continuous_pi_iff.2 fun k ↦
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) k).comp continuous_snd)

/-- Measurability of `outerProd`. -/
@[fun_prop]
theorem measurable_outerProd {N : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin N) ↦
      outerProd p.1 p.2) :=
  continuous_outerProd.measurable

/-- Coordinate gradient vector field `(∇η(x))_j = lineDeriv ℝ η x e_j`. -/
noncomputable def scalarGrad (η : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦ lineDeriv ℝ η x (EuclideanSpace.single j 1)

/-- Definitional equality expanding `scalarGrad η x`. -/
theorem scalarGrad_def (η : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarGrad η x =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦ lineDeriv ℝ η x (EuclideanSpace.single j 1) := rfl

/-- Entrywise evaluation of `scalarGrad η x`. -/
@[simp, grind =]
theorem scalarGrad_apply (η : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (j : Fin 2) :
    scalarGrad η x j = lineDeriv ℝ η x (EuclideanSpace.single j 1) := rfl

private lemma norm_euclideanSingle_one {n : ℕ} (j : Fin n) :
    ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [PiLp.single_apply, Real.norm_eq_abs, sq_abs, ite_pow, one_pow, zero_pow two_ne_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Real.sqrt_one, le_refl]

/-- Pointwise Euclidean norm bound `‖scalarGrad η x‖ ≤ √2 * ‖fderiv ℝ η x‖`. -/
theorem norm_scalarGrad_le {η : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hη : DifferentiableAt ℝ η x) :
    ‖scalarGrad η x‖ ≤ Real.sqrt 2 * ‖fderiv ℝ η x‖ := by
  have hcomp : ∀ j : Fin 2, ‖scalarGrad η x j‖ ≤ ‖fderiv ℝ η x‖ := fun j ↦ by
    rw [scalarGrad_apply, hη.lineDeriv_eq_fderiv]
    calc ‖fderiv ℝ η x (EuclideanSpace.single j (1 : ℝ))‖
        ≤ ‖fderiv ℝ η x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ η x‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_euclideanSingle_one j) (norm_nonneg _)
      _ = ‖fderiv ℝ η x‖ := mul_one _
  have hsq : ‖scalarGrad η x‖ ^ 2 ≤ (Real.sqrt 2 * ‖fderiv ℝ η x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ j : Fin 2, ‖scalarGrad η x j‖ ^ 2) ≤ 2 * ‖fderiv ℝ η x‖ ^ 2 := by
      calc (∑ j : Fin 2, ‖scalarGrad η x j‖ ^ 2)
          ≤ ∑ _j : Fin 2, ‖fderiv ℝ η x‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hcomp j) 2
        _ = 2 * ‖fderiv ℝ η x‖ ^ 2 := by simp
    refine hsum.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Gradient of `x ↦ η x ^ 2` satisfies `scalarGrad (η^2) x = (2 * η x) • scalarGrad η x`. -/
theorem scalarGrad_sq {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarGrad (fun y ↦ η y ^ 2) x = (2 * η x) • scalarGrad η x := by
  ext j
  have hd : DifferentiableAt ℝ η x := (hη.differentiable one_ne_zero) x
  have hd2 := hd.hasFDerivAt.pow 2
  rw [scalarGrad_apply, PiLp.smul_apply, smul_eq_mul, scalarGrad_apply,
    hd2.differentiableAt.lineDeriv_eq_fderiv, hd2.fderiv, hd.lineDeriv_eq_fderiv,
    smul_apply, smul_eq_mul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]

/-- Classical `(2 × N)` Jacobian matrix of a vector-valued map `u : ℝ² → ℝᴺ`. -/
noncomputable def gradMatrix {N : ℕ}
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin N) ℝ :=
  Matrix.of fun j k ↦ fderiv ℝ u x (EuclideanSpace.single j 1) k

/-- Definitional equality expanding `gradMatrix u x`. -/
theorem gradMatrix_def {N : ℕ} (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradMatrix u x = Matrix.of fun j k ↦ fderiv ℝ u x (EuclideanSpace.single j 1) k := rfl

/-- Entrywise evaluation of `gradMatrix u x`. -/
@[simp, grind =]
theorem gradMatrix_apply {N : ℕ} (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) (k : Fin N) :
    gradMatrix u x j k = fderiv ℝ u x (EuclideanSpace.single j 1) k := rfl

end OuterProduct

/-! ### 2. Distributional Product Rule and Scalar-Weight Decomposition -/

section CutoffProductRule

private lemma integrable_smul_of_bounded {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure α}
    {g : α → E} (hg : Integrable g ν) {φ : α → ℝ} (hφ : AEStronglyMeasurable φ ν)
    {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
    Integrable (fun x ↦ φ x • g x) ν := by
  refine (hg.norm.const_mul C).mono' (hφ.smul hg.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

private lemma lineDeriv_mul_of_contDiff {η φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hη : ContDiff ℝ 1 η) (hφ : ContDiff ℝ 1 φ)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    lineDeriv ℝ (fun y ↦ η y * φ y) x v =
      η x * lineDeriv ℝ φ x v + lineDeriv ℝ η x v * φ x := by
  have hdη : DifferentiableAt ℝ η x := (hη.differentiable one_ne_zero) x
  have hdφ : DifferentiableAt ℝ φ x := (hφ.differentiable one_ne_zero) x
  have hmul : HasFDerivAt (fun y ↦ η y * φ y)
      (η x • fderiv ℝ φ x + φ x • fderiv ℝ η x) x :=
    hdη.hasFDerivAt.mul hdφ.hasFDerivAt
  rw [hmul.differentiableAt.lineDeriv_eq_fderiv, hmul.fderiv,
    hdη.lineDeriv_eq_fderiv, hdφ.lineDeriv_eq_fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma continuous_scalarGrad {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η) :
    Continuous (scalarGrad η) := by
  have heq : scalarGrad η = fun x ↦
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j ↦
        fderiv ℝ η x (EuclideanSpace.single j (1 : ℝ)) := by
    ext x j
    exact (hη.differentiable one_ne_zero x).lineDeriv_eq_fderiv
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun j ↦ (hη.continuous_fderiv one_ne_zero).clm_apply continuous_const)

private lemma integrable_coe_volumeΩ {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → E}
    (hg : IntegrableOn g Ω volume) :
    Integrable (fun x : Ω ↦ g x.1) (MeasureTheory.volumeΩ Ω) := by
  have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  rw [IntegrableOn, ← MeasureTheory.map_subtype_val_volumeΩ Ω] at hg
  exact hincl.integrable_map_iff.1 hg

private lemma integrable_outerProd_volumeΩ {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_supp : HasCompactSupport η)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : IntegrableOn u Ω volume) :
    Integrable (fun x : Ω ↦ outerProd (scalarGrad η x.1) (u x.1)) (MeasureTheory.volumeΩ Ω) := by
  obtain ⟨Cfd, hCfd⟩ :=
    (hη.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hη_supp.fderiv ℝ)
  have hu_coe := integrable_coe_volumeΩ hu
  have hmeas : AEStronglyMeasurable (fun x : Ω ↦ outerProd (scalarGrad η x.1) (u x.1))
      (MeasureTheory.volumeΩ Ω) :=
    Continuous.comp_aestronglyMeasurable
      (g := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin N) ↦ outerProd p.1 p.2)
      continuous_outerProd
      (((continuous_scalarGrad hη).comp continuous_subtype_val).aestronglyMeasurable.prodMk
        hu_coe.aestronglyMeasurable)
  refine (hu_coe.norm.const_mul (2 * Cfd)).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hd : DifferentiableAt ℝ η x.1 := (hη.differentiable one_ne_zero) x.1
  calc ‖outerProd (scalarGrad η x.1) (u x.1)‖
      ≤ Real.sqrt 2 * ‖scalarGrad η x.1‖ * ‖u x.1‖ := norm_outerProd_le _ _
    _ ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖fderiv ℝ η x.1‖) * ‖u x.1‖ := by
        gcongr
        exact norm_scalarGrad_le hd
    _ ≤ Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖u x.1‖ := by
        gcongr
        exact hCfd x.1
    _ = 2 * Cfd * ‖u x.1‖ := by
        calc Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖u x.1‖
            = (Real.sqrt 2 * Real.sqrt 2) * Cfd * ‖u x.1‖ := by ring
          _ = 2 * Cfd * ‖u x.1‖ := by rw [Real.mul_self_sqrt (by norm_num)]

private lemma norm_entry_le_frobenius {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin m) (k : Fin n) : ‖M j k‖ ≤ ‖M‖ := by
  have hsq : ‖M j k‖ ^ 2 ≤ ‖M‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hk : ‖M j k‖ ^ (2 : ℝ) ≤ ∑ k' : Fin n, ‖M j k'‖ ^ (2 : ℝ) :=
      Finset.single_le_sum (f := fun k' ↦ ‖M j k'‖ ^ (2 : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ k)
    have hj : (∑ k' : Fin n, ‖M j k'‖ ^ (2 : ℝ)) ≤
        ∑ j' : Fin m, ∑ k' : Fin n, ‖M j' k'‖ ^ (2 : ℝ) :=
      Finset.single_le_sum (f := fun j' ↦ ∑ k' : Fin n, ‖M j' k'‖ ^ (2 : ℝ))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ j)
    simpa only [Real.rpow_two] using hk.trans hj
  exact le_of_sq_le_sq hsq (norm_nonneg M)

private lemma integrable_matrixEntry_real {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (ν : Measure α) {F : α → Matrix (Fin N) (Fin n) ℝ} (hF : Integrable F ν)
    (j : Fin N) (k : Fin n) :
    Integrable (fun x ↦ F x j k) ν := by
  have hmeas : AEStronglyMeasurable (fun x ↦ F x j k) ν := by
    have hcont : Continuous (fun M : Matrix (Fin N) (Fin n) ℝ ↦ M j k) :=
      (continuous_apply k).comp (continuous_apply j)
    exact hcont.comp_aestronglyMeasurable hF.aestronglyMeasurable
  exact hF.norm.mono' hmeas (ae_of_all _ fun x ↦ norm_entry_le_frobenius (F x) j k)

private lemma integrable_testFun_withDensityᵥ_entry {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (ν : Measure Ω) {f : Ω → ℝ} (hf : Integrable f ν) (ψ : TestFunction Ω ℝ 1) :
    (ν.withDensityᵥ f).Integrable (fun x : Ω ↦ ψ x.1) := by
  obtain ⟨C, hC⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ hf]
  have : IsFiniteMeasure (ν.withDensity fun x ↦ ‖f x‖ₑ) := isFiniteMeasure_withDensity hf.2.ne
  exact Integrable.of_bound
    ((ψ.continuous.comp continuous_subtype_val).aestronglyMeasurable.mono_ac
      (withDensity_absolutelyContinuous _ _))
    C (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x.1)

private lemma integral_add_withDensityᵥ_entry {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (ν₁ ν₂ : Measure Ω)
    {F₁ : Ω → Matrix (Fin 2) (Fin N) ℝ} (hF₁ : Integrable F₁ ν₁)
    {F₂ : Ω → Matrix (Fin 2) (Fin N) ℝ} (hF₂ : Integrable F₂ ν₂)
    (ψ : TestFunction Ω ℝ 1) (k : Fin N) (j : Fin 2) :
    ∫ᵛ x : Ω, ψ x ∂[ContinuousLinearMap.mul ℝ ℝ;
        ((ν₁.withDensityᵥ F₁ + ν₂.withDensityᵥ F₂).matrixTranspose).matrixEntry k j] =
      (∫ x : Ω, ψ x.1 * F₁ x j k ∂ν₁) + ∫ x : Ω, ψ x.1 * F₂ x j k ∂ν₂ := by
  have h1 : Integrable (fun x ↦ F₁ x j k) ν₁ := integrable_matrixEntry_real ν₁ hF₁ j k
  have h2 : Integrable (fun x ↦ F₂ x j k) ν₂ := integrable_matrixEntry_real ν₂ hF₂ j k
  have hm1 : (ν₁.withDensityᵥ F₁).matrixEntry j k = ν₁.withDensityᵥ (fun x ↦ F₁ x j k) :=
    VectorMeasure.matrixEntry_withDensityᵥ hF₁ j k
  have hm2 : (ν₂.withDensityᵥ F₂).matrixEntry j k = ν₂.withDensityᵥ (fun x ↦ F₂ x j k) :=
    VectorMeasure.matrixEntry_withDensityᵥ hF₂ j k
  have hadd := VectorMeasure.integral_add_vectorMeasure (B := ContinuousLinearMap.mul ℝ ℝ)
    (integrable_testFun_withDensityᵥ_entry ν₁ h1 ψ)
    (integrable_testFun_withDensityᵥ_entry ν₂ h2 ψ)
  rw [VectorMeasure.matrixEntry_matrixTranspose, VectorMeasure.matrixEntry_add, hm1, hm2, hadd,
    VectorMeasure.integral_withDensityᵥ (ContinuousLinearMap.mul ℝ ℝ) h1
      (integrable_testFun_withDensityᵥ_entry ν₁ h1 ψ),
    VectorMeasure.integral_withDensityᵥ (ContinuousLinearMap.mul ℝ ℝ) h2
      (integrable_testFun_withDensityᵥ_entry ν₂ h2 ψ)]
  simp only [ContinuousLinearMap.mul_apply']

private def mulTestFun {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η) (φ : TestFunction Ω ℝ 1) :
    TestFunction Ω ℝ 1 where
  toFun := fun x ↦ η x * φ x
  contDiff' := hη.mul φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.mul_left
  tsupport_subset' := tsupport_mul_subset_right.trans φ.tsupport_subset

/-- Distributional product rule for `η u` on an open set `Ω ⊂ ℝ²` when `η ∈ C₀¹(Ω)`
and `u ∈ BV(Ω; ℝᴺ)`. -/
theorem hasDistributionalDeriv_smul_cutoff {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_supp : HasCompactSupport η)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : MeasureTheory.MemBVVec Ω u) :
    MeasureTheory.HasDistributionalDeriv Ω (fun x ↦ η x • u x)
      (((MeasureTheory.volumeΩ Ω).withDensityᵥ
          (fun x : Ω ↦ η x.1 • acGrad Ω u x.1 + outerProd (scalarGrad η x.1) (u x.1)) +
        (singularGradVar Ω u).withDensityᵥ
          (fun x : Ω ↦ η x.1 • singularPolar Ω u x)).matrixTranspose) := by
  obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hη_supp
  obtain ⟨hu_int, hu_ibp⟩ := MeasureTheory.hasDistributionalDeriv_def.1 hu.hasDistributionalDeriv
  have hprod_int : IntegrableOn (fun x ↦ η x • u x) Ω volume :=
    integrable_smul_of_bounded hu_int hη.continuous.aestronglyMeasurable hCη
  have hac_coe : Integrable (fun x : Ω ↦ acGrad Ω u x.1) (MeasureTheory.volumeΩ Ω) :=
    integrable_coe_volumeΩ (integrableOn_acGrad Ω u)
  have hG_coe := integrable_outerProd_volumeΩ hη hη_supp hu_int
  have hwac_int : Integrable
      (fun x : Ω ↦ η x.1 • acGrad Ω u x.1 + outerProd (scalarGrad η x.1) (u x.1))
      (MeasureTheory.volumeΩ Ω) :=
    (integrable_smul_of_bounded hac_coe
      (hη.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (fun x ↦ hCη x.1)).add hG_coe
  have hpol_coe := integrable_singularPolar Ω u
  have hwsing_int : Integrable (fun x : Ω ↦ η x.1 • singularPolar Ω u x)
      (singularGradVar Ω u) :=
    integrable_smul_of_bounded hpol_coe
      (hη.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (fun x ↦ hCη x.1)
  refine MeasureTheory.hasDistributionalDeriv_def.2 ⟨hprod_int, fun φ k j ↦ ?_⟩
  let ηφ := mulTestFun hη φ
  have hibp_ηφ := hu_ibp ηφ k j
  have hgrad_u :
      ((MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ acGrad Ω u x.1) +
        (singularGradVar Ω u).withDensityᵥ (singularPolar Ω u)).matrixTranspose =
        MeasureTheory.distributionalDeriv Ω u := by
    have h1 : gradMeasure Ω u =
        (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ acGrad Ω u x.1) +
          (singularGradVar Ω u).withDensityᵥ (singularPolar Ω u) := by
      rw [gradMeasure_eq_add, singularGrad_eq_withDensityᵥ]
    have hmt : (gradMeasure Ω u).matrixTranspose = MeasureTheory.distributionalDeriv Ω u := by
      ext s
      by_cases hs : MeasurableSet s
      · simp [gradMeasure_def, VectorMeasure.matrixTranspose_apply]
      · simp [VectorMeasure.not_measurable _ hs]
    rw [← h1, hmt]
  have hrhs_ηφ := integral_add_withDensityᵥ_entry (MeasureTheory.volumeΩ Ω)
    (singularGradVar Ω u) hac_coe hpol_coe ηφ k j
  rw [hgrad_u] at hrhs_ηφ
  have hrhs_φ := integral_add_withDensityᵥ_entry (MeasureTheory.volumeΩ Ω)
    (singularGradVar Ω u) hwac_int hwsing_int φ k j
  have hint_extra : IntegrableOn
      (fun x ↦ lineDeriv ℝ η x (EuclideanSpace.single j (1 : ℝ)) * u x k * φ x) Ω volume := by
    have h1 : IntegrableOn (fun x ↦ outerProd (scalarGrad η x) (u x) j k) Ω volume := by
      have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
        MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
      rw [IntegrableOn, ← MeasureTheory.map_subtype_val_volumeΩ Ω]
      exact hincl.integrable_map_iff.2 (integrable_matrixEntry_real _ hG_coe j k)
    obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    exact (Integrable.mul_bdd h1 φ.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ hCφ x)).congr (ae_of_all _ fun x ↦ by
        simp [outerProd_apply, scalarGrad_apply])
  have hint_ηφ : IntegrableOn (fun x ↦ u x k *
      lineDeriv ℝ (ηφ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j (1 : ℝ)))
      Ω volume := by
    obtain ⟨Cη', hCη'⟩ :=
      ((hη.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).bounded_above_of_compact_support
        ((hη_supp.fderiv ℝ).comp_left
          (g := fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j (1 : ℝ)))
          (zero_apply (EuclideanSpace.single j (1 : ℝ))))
    obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    obtain ⟨Cφ', hCφ'⟩ :=
      ((φ.contDiff.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).bounded_above_of_compact_support
        ((φ.hasCompactSupport.fderiv ℝ).comp_left
          (g := fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j (1 : ℝ)))
          (zero_apply (EuclideanSpace.single j (1 : ℝ))))
    have hu_k : IntegrableOn (fun x ↦ u x k) Ω volume :=
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).integrable_comp hu_int
    have hcont : Continuous (fun x ↦ lineDeriv ℝ (ηφ : EuclideanSpace ℝ (Fin 2) → ℝ) x
        (EuclideanSpace.single j (1 : ℝ))) := by
      have heq : (fun x ↦ lineDeriv ℝ (ηφ : EuclideanSpace ℝ (Fin 2) → ℝ) x
          (EuclideanSpace.single j (1 : ℝ))) =
          fun x ↦ fderiv ℝ (ηφ : EuclideanSpace ℝ (Fin 2) → ℝ) x
            (EuclideanSpace.single j (1 : ℝ)) :=
        funext fun x ↦ (ηφ.contDiff.differentiable one_ne_zero x).lineDeriv_eq_fderiv
      rw [heq]
      exact (ηφ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
    refine (integrable_smul_of_bounded hu_k hcont.aestronglyMeasurable
      (C := Cη * Cφ' + Cη' * Cφ) fun x ↦ ?_).congr (ae_of_all _ fun x ↦ mul_comm _ _)
    have hld : lineDeriv ℝ (ηφ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) =
        η x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) +
          lineDeriv ℝ η x (EuclideanSpace.single j 1) * φ x :=
      lineDeriv_mul_of_contDiff hη φ.contDiff x (EuclideanSpace.single j 1)
    rw [hld]
    have hCη_nn : 0 ≤ Cη := (norm_nonneg (η 0)).trans (hCη 0)
    have hCη'_nn : 0 ≤ Cη' := (norm_nonneg _).trans (hCη' 0)
    have h1 : |η x| ≤ Cη := hCη x
    have h2 : |lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j (1 : ℝ))| ≤
        Cφ' := by
      rw [← Real.norm_eq_abs, (φ.contDiff.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
      exact hCφ' x
    have h3 : |lineDeriv ℝ η x (EuclideanSpace.single j (1 : ℝ))| ≤ Cη' := by
      rw [← Real.norm_eq_abs, (hη.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
      exact hCη' x
    have h4 : |φ x| ≤ Cφ := hCφ x
    calc ‖η x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) +
          lineDeriv ℝ η x (EuclideanSpace.single j 1) * φ x‖
        ≤ |η x| * |lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1)| +
            |lineDeriv ℝ η x (EuclideanSpace.single j 1)| * |φ x| := by
          rw [Real.norm_eq_abs]
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ Cη * Cφ' + Cη' * Cφ := by gcongr
  have hvol_eq :
      (∫ x : Ω, φ x.1 * (η x.1 * acGrad Ω u x.1 j k + outerProd (scalarGrad η x.1) (u x.1) j k)
          ∂MeasureTheory.volumeΩ Ω) =
        (∫ x : Ω, ηφ x.1 * acGrad Ω u x.1 j k ∂MeasureTheory.volumeΩ Ω) +
          ∫ x in Ω, lineDeriv ℝ η x (EuclideanSpace.single j 1) * u x k * φ x := by
    have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
      MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
    have hset : (∫ x in Ω, lineDeriv ℝ η x (EuclideanSpace.single j 1) * u x k * φ x) =
        ∫ x : Ω, φ x.1 * outerProd (scalarGrad η x.1) (u x.1) j k ∂MeasureTheory.volumeΩ Ω := by
      rw [← MeasureTheory.map_subtype_val_volumeΩ Ω, hincl.integral_map]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [outerProd_apply, scalarGrad_apply, mul_comm, mul_assoc]
    rw [hset, ← integral_add]
    · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change φ x.1 * (η x.1 * acGrad Ω u x.1 j k + outerProd (scalarGrad η x.1) (u x.1) j k) =
        η x.1 * φ x.1 * acGrad Ω u x.1 j k +
          φ x.1 * outerProd (scalarGrad η x.1) (u x.1) j k
      ring
    · obtain ⟨Cφ, hCφ⟩ := ηφ.continuous.bounded_above_of_compact_support ηφ.hasCompactSupport
      exact (integrable_matrixEntry_real _ hac_coe j k).bdd_mul
        (ηφ.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (ae_of_all _ fun x ↦ hCφ x.1)
    · obtain ⟨Cφ, hCφ⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
      exact (integrable_matrixEntry_real _ hG_coe j k).bdd_mul
        (φ.continuous.comp continuous_subtype_val).aestronglyMeasurable
        (ae_of_all _ fun x ↦ hCφ x.1)
  have hlhs :
      ∫ x in Ω, (η x • u x) k *
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) =
        (∫ x in Ω, u x k *
            lineDeriv ℝ (ηφ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1)) -
          ∫ x in Ω, lineDeriv ℝ η x (EuclideanSpace.single j 1) * u x k * φ x := by
    rw [← integral_sub hint_ηφ hint_extra]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    have hld : lineDeriv ℝ (ηφ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) =
        η x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) +
          lineDeriv ℝ η x (EuclideanSpace.single j 1) * φ x :=
      lineDeriv_mul_of_contDiff hη φ.contDiff x (EuclideanSpace.single j 1)
    rw [hld]
    change (η x * u x k) * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x
        (EuclideanSpace.single j 1) =
      u x k * (η x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x (EuclideanSpace.single j 1) +
        lineDeriv ℝ η x (EuclideanSpace.single j 1) * φ x) -
      lineDeriv ℝ η x (EuclideanSpace.single j 1) * u x k * φ x
    ring
  rw [hlhs, hibp_ηφ, hrhs_ηφ, hrhs_φ]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hvol_eq]
  have hsing_eq :
      (∫ x : Ω, φ x.1 * (η x.1 * singularPolar Ω u x j k) ∂singularGradVar Ω u) =
        ∫ x : Ω, ηφ x.1 * singularPolar Ω u x j k ∂singularGradVar Ω u := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change φ x.1 * (η x.1 * singularPolar Ω u x j k) =
      η x.1 * φ x.1 * singularPolar Ω u x j k
    ring
  rw [hsing_eq]
  ring

private lemma mutuallySingular_singularGradVar_withDensityᵥ {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    {H : Ω → Matrix (Fin 2) (Fin N) ℝ} (hH : Integrable H (singularGradVar Ω u))
    (j : Fin 2) (k : Fin N) :
    ((singularGradVar Ω u).withDensityᵥ H).matrixEntry j k ⟂ᵥ
      (MeasureTheory.volumeΩ Ω).toENNRealVectorMeasure := by
  have hj : Integrable (fun x ↦ H x j k) (singularGradVar Ω u) :=
    integrable_matrixEntry_real (singularGradVar Ω u) hH j k
  have hme : ((singularGradVar Ω u).withDensityᵥ H).matrixEntry j k =
      (singularGradVar Ω u).withDensityᵥ (fun x ↦ H x j k) :=
    VectorMeasure.matrixEntry_withDensityᵥ hH j k
  rw [hme, SignedMeasure.mutuallySingular_ennreal_iff, SignedMeasure.totalVariation_eq_variation,
    VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure, Measure.variation_withDensityᵥ hj]
  exact (mutuallySingular_singularGradVar Ω u).mono_ac
    (withDensity_absolutelyContinuous _ _) Measure.AbsolutelyContinuous.rfl

private lemma withDensity_lsmul_singularGrad_eq {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    {h : Ω → ℝ} (hh_meas : Measurable h) (hh_bdd : ∃ C, ∀ x, |h x| ≤ C) :
    (singularGrad Ω u).withDensity h (ContinuousLinearMap.lsmul ℝ ℝ) =
      (singularGradVar Ω u).withDensityᵥ (fun x ↦ h x • singularPolar Ω u x) := by
  obtain ⟨C, hC⟩ := hh_bdd
  have hpol := integrable_singularPolar Ω u
  have hhpol : Integrable (fun x ↦ h x • singularPolar Ω u x) (singularGradVar Ω u) :=
    integrable_smul_of_bounded hpol hh_meas.aestronglyMeasurable hC
  have hh_int : (singularGrad Ω u).Integrable h := by
    rw [VectorMeasure.Integrable, ← singularGradVar_def]
    exact Integrable.of_bound hh_meas.aestronglyMeasurable C
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  refine VectorMeasure.ext fun s hs ↦ ?_
  rw [singularGrad_eq_withDensityᵥ Ω u, VectorMeasure.withDensity_apply,
    withDensityᵥ_apply hhpol hs, VectorMeasure.restrict_withDensityᵥ hpol hs,
    VectorMeasure.integral_withDensityᵥ (ContinuousLinearMap.lsmul ℝ ℝ) hpol.restrict]
  · simp only [ContinuousLinearMap.lsmul_apply]
  · have : IsFiniteMeasure (((singularGradVar Ω u).restrict s).withDensity
        fun x ↦ ‖singularPolar Ω u x‖ₑ) :=
      isFiniteMeasure_withDensity hpol.restrict.2.ne
    rw [VectorMeasure.Integrable, Measure.variation_withDensityᵥ hpol.restrict]
    exact Integrable.of_bound
      (hh_meas.aestronglyMeasurable.mono_ac ((withDensity_absolutelyContinuous _ _).trans
        Measure.restrict_le_self.absolutelyContinuous))
      C (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  · rwa [← singularGrad_eq_withDensityᵥ Ω u]

private lemma smul_withDensityᵥ_eq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure α) {ξ : α → E} (hξ : Integrable ξ ν) (c : ℝ) :
    c • ν.withDensityᵥ ξ = ν.withDensityᵥ (fun x ↦ c • ξ x) := by
  refine VectorMeasure.ext fun s hs ↦ ?_
  change c • (ν.withDensityᵥ ξ) s = (ν.withDensityᵥ (c • ξ)) s
  rw [withDensityᵥ_apply hξ hs, withDensityᵥ_apply (hξ.smul c) hs, ← integral_smul]
  rfl

private lemma matrixTranspose_add_eq {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (μ₁ μ₂ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) :
    (μ₁ + μ₂).matrixTranspose = μ₁.matrixTranspose + μ₂.matrixTranspose := by
  refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
  rw [VectorMeasure.matrixEntry_matrixTranspose, VectorMeasure.matrixEntry_add,
    VectorMeasure.matrixEntry_add, VectorMeasure.matrixEntry_matrixTranspose,
    VectorMeasure.matrixEntry_matrixTranspose]

private lemma matrixTranspose_smul_eq {α : Type*} [MeasurableSpace α] {N n : ℕ}
    (c : ℝ) (μ : VectorMeasure α (Matrix (Fin N) (Fin n) ℝ)) :
    (c • μ).matrixTranspose = c • μ.matrixTranspose := by
  refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
  rw [VectorMeasure.matrixEntry_matrixTranspose, VectorMeasure.matrixEntry_smul,
    VectorMeasure.matrixEntry_smul, VectorMeasure.matrixEntry_matrixTranspose]

/-- Exact Lebesgue decomposition of `gradMeasure Ω (a • u + ε • η • w)` when `u, w ∈ BV(Ω; ℝᴺ)`
and `η ∈ C₀¹(Ω)`. -/
theorem gradMeasure_linear_smul_cutoff {N : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_supp : HasCompactSupport η)
    {u w v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : MeasureTheory.MemBVVec Ω u) (hw : MeasureTheory.MemBVVec Ω w)
    (a ε : ℝ) (hv : ∀ x, v x = a • u x + ε • (η x • w x)) :
    gradMeasure Ω v =
      (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦
        a • acGrad Ω u x.1 +
          ε • (η x.1 • acGrad Ω w x.1 + outerProd (scalarGrad η x.1) (w x.1))) +
        ((singularGradVar Ω u).withDensityᵥ (fun x ↦ a • singularPolar Ω u x) +
          (singularGradVar Ω w).withDensityᵥ (fun x ↦ (ε * η x.1) • singularPolar Ω w x)) := by
  have heq : v = a • u + ε • (fun x ↦ η x • w x) := funext hv
  have hprod := hasDistributionalDeriv_smul_cutoff hη hη_supp hw
  have hsmul := hprod.smul ε
  have hu_smul := hu.hasDistributionalDeriv.smul a
  have hsum := hu_smul.add hsmul
  rw [← heq] at hsum
  have hmt : ∀ (μ : VectorMeasure Ω (Matrix (Fin 2) (Fin N) ℝ)),
      μ.matrixTranspose.matrixTranspose = μ := fun μ ↦ by
    ext s
    by_cases hs : MeasurableSet s
    · simp [VectorMeasure.matrixTranspose_apply]
    · simp [VectorMeasure.not_measurable _ hs]
  have hgrad : gradMeasure Ω v =
      a • gradMeasure Ω u + ε • ((MeasureTheory.volumeΩ Ω).withDensityᵥ
        (fun x : Ω ↦ η x.1 • acGrad Ω w x.1 + outerProd (scalarGrad η x.1) (w x.1)) +
        (singularGradVar Ω w).withDensityᵥ (fun x ↦ η x.1 • singularPolar Ω w x)) := by
    rw [gradMeasure_def, MeasureTheory.distributionalDeriv_eq hsum,
      matrixTranspose_add_eq, matrixTranspose_smul_eq,
      matrixTranspose_smul_eq, hmt]
    rfl
  obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hη_supp
  obtain ⟨hw_int, _⟩ := MeasureTheory.hasDistributionalDeriv_def.1 hw.hasDistributionalDeriv
  have hac_u := integrable_coe_volumeΩ (integrableOn_acGrad Ω u)
  have hac_w := integrable_coe_volumeΩ (integrableOn_acGrad Ω w)
  have hG_w := integrable_outerProd_volumeΩ hη hη_supp hw_int
  have hwac_w : Integrable
      (fun x : Ω ↦ η x.1 • acGrad Ω w x.1 + outerProd (scalarGrad η x.1) (w x.1))
      (MeasureTheory.volumeΩ Ω) :=
    (integrable_smul_of_bounded hac_w
      (hη.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (fun x ↦ hCη x.1)).add hG_w
  have hpol_u := integrable_singularPolar Ω u
  have hpol_w := integrable_singularPolar Ω w
  have hwsing_w : Integrable (fun x ↦ η x.1 • singularPolar Ω w x)
      (singularGradVar Ω w) :=
    integrable_smul_of_bounded hpol_w
      (hη.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (fun x ↦ hCη x.1)
  have hac_comb :
      a • (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ acGrad Ω u x.1) +
        ε • (MeasureTheory.volumeΩ Ω).withDensityᵥ
          (fun x : Ω ↦ η x.1 • acGrad Ω w x.1 + outerProd (scalarGrad η x.1) (w x.1)) =
      (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦
        a • acGrad Ω u x.1 +
          ε • (η x.1 • acGrad Ω w x.1 + outerProd (scalarGrad η x.1) (w x.1))) := by
    rw [smul_withDensityᵥ_eq _ hac_u a, smul_withDensityᵥ_eq _ hwac_w ε]
    exact (withDensityᵥ_add (Integrable.smul a hac_u) (Integrable.smul ε hwac_w)).symm
  have hsing_u_eq : a • (singularGradVar Ω u).withDensityᵥ (singularPolar Ω u) =
      (singularGradVar Ω u).withDensityᵥ (fun x ↦ a • singularPolar Ω u x) :=
    smul_withDensityᵥ_eq _ hpol_u a
  have hsing_w_eq : ε • (singularGradVar Ω w).withDensityᵥ (fun x ↦ η x.1 • singularPolar Ω w x) =
      (singularGradVar Ω w).withDensityᵥ (fun x ↦ (ε * η x.1) • singularPolar Ω w x) := by
    rw [smul_withDensityᵥ_eq _ hwsing_w ε]
    congr 1
    ext x j k
    simp [mul_assoc]
  rw [hgrad, gradMeasure_eq_add Ω u, singularGrad_eq_withDensityᵥ Ω u, smul_add, smul_add,
    hsing_u_eq, hsing_w_eq]
  calc (a • (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ acGrad Ω u x.1) +
        (singularGradVar Ω u).withDensityᵥ (fun x ↦ a • singularPolar Ω u x)) +
      (ε • (MeasureTheory.volumeΩ Ω).withDensityᵥ
          (fun x : Ω ↦ η x.1 • acGrad Ω w x.1 + outerProd (scalarGrad η x.1) (w x.1)) +
        (singularGradVar Ω w).withDensityᵥ (fun x ↦ (ε * η x.1) • singularPolar Ω w x))
      = (a • (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ acGrad Ω u x.1) +
          ε • (MeasureTheory.volumeΩ Ω).withDensityᵥ
            (fun x : Ω ↦ η x.1 • acGrad Ω w x.1 + outerProd (scalarGrad η x.1) (w x.1))) +
        ((singularGradVar Ω u).withDensityᵥ (fun x ↦ a • singularPolar Ω u x) +
          (singularGradVar Ω w).withDensityᵥ (fun x ↦ (ε * η x.1) • singularPolar Ω w x)) := by
          abel
    _ = (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦
          a • acGrad Ω u x.1 +
            ε • (η x.1 • acGrad Ω w x.1 + outerProd (scalarGrad η x.1) (w x.1))) +
        ((singularGradVar Ω u).withDensityᵥ (fun x ↦ a • singularPolar Ω u x) +
          (singularGradVar Ω w).withDensityᵥ (fun x ↦ (ε * η x.1) • singularPolar Ω w x)) := by
          rw [hac_comb]

/-- Exact evaluation of `relaxedEnergy f Ω v` when `gradMeasure Ω v` is the sum of an absolutely
continuous density `F_ac` and a nonnegative continuous scalar weight multiplying
`singularGrad Ω u`. -/
theorem relaxedEnergy_withDensity_nonneg_eq {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    {F_ac : Ω → Matrix (Fin 2) (Fin N) ℝ} (hF_ac : Integrable F_ac (MeasureTheory.volumeΩ Ω))
    {h_sing : Ω → ℝ} (hh_cont : Continuous h_sing) (hh_bdd : ∃ C, ∀ x, |h_sing x| ≤ C)
    (hh_nonneg : ∀ x, 0 ≤ h_sing x)
    (hgrad : gradMeasure Ω v =
      (MeasureTheory.volumeΩ Ω).withDensityᵥ F_ac +
        (singularGrad Ω u).withDensity h_sing (ContinuousLinearMap.lsmul ℝ ℝ)) :
    relaxedEnergy f Ω v =
      (∫ x : Ω, f (F_ac x) ∂MeasureTheory.volumeΩ Ω) +
        ∫ x : Ω, h_sing x * recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u) := by
  have hsing_with : (singularGrad Ω u).withDensity h_sing (ContinuousLinearMap.lsmul ℝ ℝ) =
      (singularGradVar Ω u).withDensityᵥ (fun x ↦ h_sing x • singularPolar Ω u x) :=
    withDensity_lsmul_singularGrad_eq Ω u hh_cont.measurable hh_bdd
  obtain ⟨C, hC⟩ := hh_bdd
  have hpol_u := integrable_singularPolar Ω u
  have hH_sing : Integrable (fun x ↦ h_sing x • singularPolar Ω u x) (singularGradVar Ω u) :=
    integrable_smul_of_bounded hpol_u hh_cont.aestronglyMeasurable hC
  have hac_ae : ∀ᵐ x : Ω ∂MeasureTheory.volumeΩ Ω, acGrad Ω v x.1 = F_ac x := by
    have hentry : ∀ (j : Fin 2) (k : Fin N),
        ∀ᵐ x : Ω ∂MeasureTheory.volumeΩ Ω, acGrad Ω v x.1 j k = F_ac x j k := by
      intro j k
      have hj := integrable_matrixEntry_real (MeasureTheory.volumeΩ Ω) hF_ac j k
      have hsum : (gradMeasure Ω v).matrixEntry j k =
          ((singularGradVar Ω u).withDensityᵥ
            (fun x ↦ h_sing x • singularPolar Ω u x)).matrixEntry j k +
          (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x ↦ F_ac x j k) := by
        rw [hgrad, hsing_with, VectorMeasure.matrixEntry_add, add_comm]
        congr 1
        exact VectorMeasure.matrixEntry_withDensityᵥ hF_ac j k
      have hsing := mutuallySingular_singularGradVar_withDensityᵥ Ω u hH_sing j k
      filter_upwards [SignedMeasure.eq_rnDeriv _ _ hj hsing hsum] with x hx
      rw [acGrad_coe_apply]
      exact hx.symm
    filter_upwards [eventually_all.2 fun j ↦ eventually_all.2 fun k ↦ hentry j k] with x hx
    ext j k
    exact hx j k
  have hsing_eq : singularGrad Ω v =
      (singularGrad Ω u).withDensity h_sing (ContinuousLinearMap.lsmul ℝ ℝ) := by
    refine VectorMeasure.ext_matrixEntry fun j k ↦ ?_
    rw [matrixEntry_singularGrad, hsing_with]
    have hsum : (gradMeasure Ω v).matrixEntry j k =
        ((singularGradVar Ω u).withDensityᵥ
          (fun x ↦ h_sing x • singularPolar Ω u x)).matrixEntry j k +
        (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x ↦ F_ac x j k) := by
      rw [hgrad, hsing_with, VectorMeasure.matrixEntry_add, add_comm]
      congr 1
      exact VectorMeasure.matrixEntry_withDensityᵥ hF_ac j k
    have hsing := mutuallySingular_singularGradVar_withDensityᵥ Ω u hH_sing j k
    exact (SignedMeasure.eq_singularPart _ _ hsing hsum).symm
  have hac_int : (∫ x in Ω, f (acGrad Ω v x)) =
      ∫ x : Ω, f (F_ac x) ∂MeasureTheory.volumeΩ Ω := by
    have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
      MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
    rw [← MeasureTheory.map_subtype_val_volumeΩ Ω, hincl.integral_map]
    exact integral_congr_ae (hac_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hrec_int :
      (∫ x : Ω, recessionIntegrand f (singularPolar Ω v x) ∂(singularGradVar Ω v)) =
        ∫ x : Ω, h_sing x * recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u) := by
    have hv_pol := singularGrad_eq_withDensityᵥ Ω v
    have hv_norm := ae_norm_singularPolar_eq_one Ω v
    have hu_norm := ae_norm_singularPolar_eq_one Ω u
    simp_rw [singularGradVar_def, hsing_eq] at hv_pol hv_norm ⊢
    exact integral_polar_withDensity_nonneg (singularGrad Ω u) hpol_u
      (singularGrad_eq_withDensityᵥ Ω u) hu_norm hh_cont.aestronglyMeasurable
      ⟨C, hC⟩ hh_nonneg (recessionIntegrand f)
      (measurable_singularPolar Ω v) hv_pol hv_norm
  rw [relaxedEnergy_def, hac_int, hrec_int]

end CutoffProductRule

/-! ### 3. First Variation Euler–Lagrange Equations -/

section EulerLagrange

private lemma integrableOn_acGrad_perturbation {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_supp : HasCompactSupport η)
    {u w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hw_int : IntegrableOn w Ω volume) :
    IntegrableOn (fun x ↦ η x • acGrad Ω u x + outerProd (scalarGrad η x) (w x)) Ω volume := by
  obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hη_supp
  obtain ⟨Cfd, hCfd⟩ :=
    (hη.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hη_supp.fderiv ℝ)
  have hac := integrable_smul_of_bounded (integrableOn_acGrad Ω u)
    hη.continuous.aestronglyMeasurable hCη
  have hout : IntegrableOn (fun x ↦ outerProd (scalarGrad η x) (w x)) Ω volume := by
    have hmeas : AEStronglyMeasurable (fun x ↦ outerProd (scalarGrad η x) (w x))
        (volume.restrict Ω) :=
      Continuous.comp_aestronglyMeasurable
        (g := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin N) ↦ outerProd p.1 p.2)
        continuous_outerProd
        ((continuous_scalarGrad hη).aestronglyMeasurable.prodMk hw_int.aestronglyMeasurable)
    refine (hw_int.norm.const_mul (2 * Cfd)).mono' hmeas (ae_of_all _ fun x ↦ ?_)
    have hd : DifferentiableAt ℝ η x := (hη.differentiable one_ne_zero) x
    calc ‖outerProd (scalarGrad η x) (w x)‖
        ≤ Real.sqrt 2 * ‖scalarGrad η x‖ * ‖w x‖ := norm_outerProd_le _ _
      _ ≤ Real.sqrt 2 * (Real.sqrt 2 * ‖fderiv ℝ η x‖) * ‖w x‖ := by
          gcongr
          exact norm_scalarGrad_le hd
      _ ≤ Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖w x‖ := by
          gcongr
          exact hCfd x
      _ = 2 * Cfd * ‖w x‖ := by
          calc Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖w x‖
              = (Real.sqrt 2 * Real.sqrt 2) * Cfd * ‖w x‖ := by ring
            _ = 2 * Cfd * ‖w x‖ := by rw [Real.mul_self_sqrt (by norm_num)]
  exact hac.add hout

private lemma continuous_fderiv_apply_pair {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f] :
    Continuous (fun pq : Matrix (Fin 2) (Fin N) ℝ × Matrix (Fin 2) (Fin N) ℝ ↦
      fderiv ℝ f pq.1 pq.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨p₀, q₀⟩
  refine ContinuousAt.clm_apply ?_ continuous_snd.continuousAt
  exact (hf.contDiff.continuous_fderiv two_ne_zero).continuousAt.comp continuous_fst.continuousAt

/-- First-order directional derivative of the absolutely continuous integral along
`acGrad Ω u + ε • G` as `ε → 0⁺` via dominated convergence. -/
theorem tendsto_quotient_integral_ac {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (G : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin N) ℝ)
    (hG : IntegrableOn G Ω volume) :
    Tendsto
      (fun ε : ℝ ↦
        (∫ x in Ω, (f (acGrad Ω u x + ε • G x) - f (acGrad Ω u x))) / ε)
      (𝓝[>] 0)
      (𝓝 (∫ x in Ω, fderiv ℝ f (acGrad Ω u x) (G x))) := by
  have heq_int : (fun ε : ℝ ↦
      (∫ x in Ω, (f (acGrad Ω u x + ε • G x) - f (acGrad Ω u x))) / ε) =
      fun ε : ℝ ↦ ∫ x in Ω, ε⁻¹ * (f (acGrad Ω u x + ε • G x) - f (acGrad Ω u x)) := by
    ext ε
    rw [div_eq_inv_mul, ← integral_const_mul]
  rw [heq_int]
  obtain ⟨A, hA, hlip⟩ := hf.lipschitzWith
  have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun x ↦ ε⁻¹ * (f (acGrad Ω u x + ε • G x) - f (acGrad Ω u x))) (volume.restrict Ω) :=
    Eventually.of_forall fun ε ↦ by
      refine AEStronglyMeasurable.const_mul ?_ ε⁻¹
      exact (hf.contDiff.continuous.comp_aestronglyMeasurable
        ((measurable_acGrad Ω u).aestronglyMeasurable.add
          (hG.aestronglyMeasurable.const_smul ε))).sub
        (hf.contDiff.continuous.comp_aestronglyMeasurable
          (measurable_acGrad Ω u).aestronglyMeasurable)
  have hbound : Integrable (fun x ↦ (A : ℝ) * ‖G x‖) (volume.restrict Ω) :=
    hG.norm.const_mul (A : ℝ)
  have hdom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume.restrict Ω,
      ‖ε⁻¹ * (f (acGrad Ω u x + ε • G x) - f (acGrad Ω u x))‖ ≤ (A : ℝ) * ‖G x‖ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ae_of_all _ fun x ↦ ?_
    rw [norm_mul, norm_inv, Real.norm_of_nonneg hε.le, Real.norm_eq_abs]
    have hdist : |f (acGrad Ω u x + ε • G x) - f (acGrad Ω u x)| ≤ (A : ℝ) * ‖ε • G x‖ := by
      have hed := hlip (acGrad Ω u x + ε • G x) (acGrad Ω u x)
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, add_sub_cancel_left,
        ENNReal.coe_nnreal_eq A, ← ENNReal.ofReal_mul (NNReal.coe_nonneg A),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg A) (norm_nonneg _))] at hed
      exact hed
    rw [norm_smul, Real.norm_of_nonneg hε.le] at hdist
    calc ε⁻¹ * |f (acGrad Ω u x + ε • G x) - f (acGrad Ω u x)|
        ≤ ε⁻¹ * ((A : ℝ) * (ε * ‖G x‖)) := mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 hε.le)
      _ = (ε⁻¹ * ε) * ((A : ℝ) * ‖G x‖) := by ring
      _ = (A : ℝ) * ‖G x‖ := by rw [inv_mul_cancel₀ hε.ne', one_mul]
  have hlim : ∀ᵐ x ∂volume.restrict Ω,
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * (f (acGrad Ω u x + ε • G x) - f (acGrad Ω u x)))
        (𝓝[>] 0) (𝓝 (fderiv ℝ f (acGrad Ω u x) (G x))) := by
    refine ae_of_all _ fun x ↦ ?_
    have hfd : HasFDerivAt f (fderiv ℝ f (acGrad Ω u x)) (acGrad Ω u x + (0 : ℝ) • G x) := by
      simpa only [zero_smul, add_zero] using
        ((hf.contDiff.differentiable two_ne_zero) (acGrad Ω u x)).hasFDerivAt
    have haff : HasDerivAt (fun t : ℝ ↦ acGrad Ω u x + t • G x) (G x) 0 := by
      have h2 : HasDerivAt (fun t : ℝ ↦ id t • G x) ((1 : ℝ) • G x) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const (G x)
      simpa only [id_eq, one_smul] using h2.const_add (acGrad Ω u x)
    have hline : HasDerivAt (fun t : ℝ ↦ f (acGrad Ω u x + t • G x))
        (fderiv ℝ f (acGrad Ω u x) (G x)) 0 := hfd.comp_hasDerivAt 0 haff
    have hslope := hline.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun _ hx ↦ ne_of_gt hx)
    refine hslope.congr (fun t ↦ ?_)
    simp [smul_eq_mul]
  exact tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ (A : ℝ) * ‖G x‖) hmeas hdom hbound hlim

private lemma firstVariation_ineq_of_eta {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : IsEntireLocalMinimizer f u)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ Ω) :
    0 ≤ (∫ x in Ω, fderiv ℝ f (acGrad Ω u x)
        (η x • acGrad Ω u x + outerProd (scalarGrad η x) (u x))) +
      ∫ x : Ω, η x.1 * recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u) := by
  have hu_loc := hu.memBVLoc
  have hu_bv := hu_loc Ω hΩ
  obtain ⟨hu_int, _⟩ := MeasureTheory.hasDistributionalDeriv_def.1 hu_bv.hasDistributionalDeriv
  let G : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin N) ℝ :=
    fun x ↦ η x • acGrad Ω u x + outerProd (scalarGrad η x) (u x)
  have hG_int : IntegrableOn G Ω volume :=
    integrableOn_acGrad_perturbation hη hη_supp hu_int
  have hsing_int : Integrable
      (fun x : Ω ↦ η x.1 * recessionIntegrand f (singularPolar Ω u x)) (singularGradVar Ω u) := by
    obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hη_supp
    exact (integrable_comp_singularPolar (f := f) Ω u).bdd_mul
      (hη.continuous.comp continuous_subtype_val).aestronglyMeasurable
      (ae_of_all _ fun x ↦ hCη x.1)
  obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hη_supp
  have hCη_nn : 0 ≤ Cη := (norm_nonneg (η 0)).trans (hCη 0)
  let ε₀ : ℝ := 1 / (2 * (Cη + 1))
  have hε₀ : 0 < ε₀ := by positivity
  have hdiff_eq : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      relaxedEnergy f Ω (fun x ↦ u x + ε • (η x • u x)) - relaxedEnergy f Ω u =
        (∫ x in Ω, f (acGrad Ω u x + ε • G x) - f (acGrad Ω u x)) +
          ε * ∫ x : Ω, η x.1 * recessionIntegrand f (singularPolar Ω u x)
            ∂(singularGradVar Ω u) := by
    intro ε ⟨hε_pos, hε_lt⟩
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) :=
      fun x ↦ u x + ε • (η x • u x)
    have h1 : gradMeasure Ω v =
        (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ acGrad Ω u x.1 + ε • G x.1) +
          ((singularGradVar Ω u).withDensityᵥ (fun x ↦ (1 : ℝ) • singularPolar Ω u x) +
            (singularGradVar Ω u).withDensityᵥ
              (fun x ↦ (ε * η x.1) • singularPolar Ω u x)) := by
      have h0 := gradMeasure_linear_smul_cutoff Ω hη hη_supp hu_bv hu_bv 1 ε fun _ ↦ rfl
      simpa only [one_smul] using h0
    have hpol := integrable_singularPolar Ω u
    have hsing_comb :
        (singularGradVar Ω u).withDensityᵥ (singularPolar Ω u) +
          (singularGradVar Ω u).withDensityᵥ (fun x ↦ (ε * η x.1) • singularPolar Ω u x) =
        (singularGrad Ω u).withDensity (fun x : Ω ↦ 1 + ε * η x.1)
          (ContinuousLinearMap.lsmul ℝ ℝ) := by
      have hwith_int : Integrable (fun x : Ω ↦ (ε * η x.1) • singularPolar Ω u x)
          (singularGradVar Ω u) := by
        refine (hpol.norm.const_mul (ε * Cη)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
        · exact ((continuous_const.mul (hη.continuous.comp
            continuous_subtype_val)).aestronglyMeasurable).smul hpol.aestronglyMeasurable
        · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hε_pos.le]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hCη x.1) hε_pos.le) (norm_nonneg _)
      symm
      refine (withDensity_lsmul_singularGrad_eq Ω u
        (continuous_const.add (continuous_const.mul
          (hη.continuous.comp continuous_subtype_val))).measurable
        ⟨1 + ε * Cη, fun x ↦ by
          have hle : |ε * η x.1| ≤ ε * Cη := by
            rw [abs_mul, abs_of_nonneg hε_pos.le]
            exact mul_le_mul_of_nonneg_left (hCη x.1) hε_pos.le
          exact (abs_add_le 1 (ε * η x.1)).trans
            (by rw [abs_one]; exact add_le_add_right hle 1)⟩).trans ?_
      rw [← withDensityᵥ_add hpol hwith_int]
      refine congrArg (singularGradVar Ω u).withDensityᵥ ?_
      funext x
      ext j k
      simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    have h1' : gradMeasure Ω v =
        (MeasureTheory.volumeΩ Ω).withDensityᵥ (fun x : Ω ↦ acGrad Ω u x.1 + ε • G x.1) +
          (singularGrad Ω u).withDensity (fun x : Ω ↦ 1 + ε * η x.1)
            (ContinuousLinearMap.lsmul ℝ ℝ) := by
      rwa [show (fun x : Ω ↦ (1 : ℝ) • singularPolar Ω u x) = singularPolar Ω u from
        funext fun x ↦ one_smul ℝ _, hsing_comb] at h1
    have hF_int : Integrable (fun x : Ω ↦ acGrad Ω u x.1 + ε • G x.1)
        (MeasureTheory.volumeΩ Ω) :=
      integrable_coe_volumeΩ ((integrableOn_acGrad Ω u).add (Integrable.smul ε hG_int))
    have hh_nonneg : ∀ x : Ω, 0 ≤ 1 + ε * η x.1 := fun x ↦ by
      have hle : |ε * η x.1| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hε_pos.le]
        calc ε * |η x.1|
            ≤ ε * Cη := mul_le_mul_of_nonneg_left (hCη x.1) hε_pos.le
          _ ≤ ε * (Cη + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
          _ ≤ (1 / (2 * (Cη + 1))) * (Cη + 1) :=
              mul_le_mul_of_nonneg_right hε_lt.le (by positivity)
          _ = 1 / 2 := by field_simp
      linarith [(abs_le.1 hle).1]
    have henergy := relaxedEnergy_withDensity_nonneg_eq (f := f) Ω u v hF_int
      (continuous_const.add (continuous_const.mul (hη.continuous.comp continuous_subtype_val)))
      ⟨1 + ε * Cη, fun x ↦ by
        have hle : |ε * η x.1| ≤ ε * Cη := by
          rw [abs_mul, abs_of_nonneg hε_pos.le]
          exact mul_le_mul_of_nonneg_left (hCη x.1) hε_pos.le
        exact (abs_add_le 1 (ε * η x.1)).trans
          (by rw [abs_one]; exact add_le_add_right hle 1)⟩
      hh_nonneg h1'
    have hac_v_eq : (∫ x : Ω, f (acGrad Ω u x.1 + ε • G x.1) ∂MeasureTheory.volumeΩ Ω) =
        ∫ x in Ω, f (acGrad Ω u x + ε • G x) := by
      have hincl : MeasurableEmbedding (Subtype.val : Ω → EuclideanSpace ℝ (Fin 2)) :=
        MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
      rw [← MeasureTheory.map_subtype_val_volumeΩ Ω, hincl.integral_map]
    have hac_sub : (∫ x in Ω, f (acGrad Ω u x + ε • G x)) - (∫ x in Ω, f (acGrad Ω u x)) =
        ∫ x in Ω, f (acGrad Ω u x + ε • G x) - f (acGrad Ω u x) := by
      have hint1 : IntegrableOn (fun x ↦ f (acGrad Ω u x + ε • G x)) Ω volume := by
        obtain ⟨_, _, _, _, A, _, B, _, hgr⟩ := hf.linearGrowth
        have hintF : IntegrableOn (fun x ↦ acGrad Ω u x + ε • G x) Ω volume :=
          (integrableOn_acGrad Ω u).add (Integrable.smul ε hG_int)
        refine ((hintF.norm.const_mul A).add
          (integrableOn_const (C := B) (hs := hΩ.measure_lt_top.ne))).mono'
          (hf.contDiff.continuous.comp_aestronglyMeasurable hintF.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg _)]
        exact (hgr _).2
      exact (integral_sub hint1 (integrableOn_comp_acGrad (f := f) hΩ u)).symm
    have hsing_sub :
        (∫ x : Ω, (1 + ε * η x.1) * recessionIntegrand f (singularPolar Ω u x)
            ∂(singularGradVar Ω u)) -
          (∫ x : Ω, recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u)) =
        ε * ∫ x : Ω, η x.1 * recessionIntegrand f (singularPolar Ω u x)
          ∂(singularGradVar Ω u) := by
      have hadd_eq : (fun x : Ω ↦ (1 + ε * η x.1) * recessionIntegrand f (singularPolar Ω u x)) =
          fun x : Ω ↦ recessionIntegrand f (singularPolar Ω u x) +
            ε * (η x.1 * recessionIntegrand f (singularPolar Ω u x)) :=
        funext fun x ↦ by ring
      have hadd_s := integral_add (integrable_comp_singularPolar (f := f) Ω u)
        (hsing_int.const_mul ε)
      rw [hadd_eq, hadd_s, integral_const_mul, add_sub_cancel_left]
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply] at henergy
    rw [henergy, hac_v_eq, relaxedEnergy_def]
    linarith
  have hnonneg : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      0 ≤ (∫ x in Ω, f (acGrad Ω u x + ε • G x) - f (acGrad Ω u x)) / ε +
        ∫ x : Ω, η x.1 * recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u) := by
    intro ε hε
    have hε_pos : 0 < ε := hε.1
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) :=
      fun x ↦ u x + ε • (η x • u x)
    have hsmul_bv : MemBVLoc (fun x ↦ ε • (η x • u x)) := fun Ω' hΩ' ↦
      (hasDistributionalDeriv_smul_cutoff hη hη_supp (hu_loc Ω' hΩ')).memBVVec.smul ε
    have hv_loc : MemBVLoc v := hu_loc.add hsmul_bv
    have hmin : relaxedEnergy f Ω u ≤ relaxedEnergy f Ω v := by
      refine ((isEntireLocalMinimizer_iff_isBounded (f := f) u).1 hu).2 Ω hΩ v hv_loc
        (tsupport η) hη_supp.isCompact hη_sub fun x hx ↦ ?_
      have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [v, hη0]
    have h0le : 0 ≤ relaxedEnergy f Ω v - relaxedEnergy f Ω u := sub_nonneg.2 hmin
    rw [hdiff_eq ε hε] at h0le
    have hdiv := div_nonneg h0le hε_pos.le
    rwa [add_div, mul_div_cancel_left₀ _ hε_pos.ne'] at hdiv
  have htend : Tendsto
      (fun ε : ℝ ↦ (∫ x in Ω, f (acGrad Ω u x + ε • G x) - f (acGrad Ω u x)) / ε +
        ∫ x : Ω, η x.1 * recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u))
      (𝓝[>] 0)
      (𝓝 ((∫ x in Ω, fderiv ℝ f (acGrad Ω u x) (G x)) +
        ∫ x : Ω, η x.1 * recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u))) :=
    (tendsto_quotient_integral_ac G hG_int).add tendsto_const_nhds
  exact ge_of_tendsto htend (Filter.Eventually.mono (Ioo_mem_nhdsGT hε₀) hnonneg)

/-- **Equation `(2.1)` of Bildhauer–Fuchs (`arXiv:2610.14321`)**: First-variation identity for an
entire local minimizer `u` of `relaxedEnergy f` under scalar cutoff perturbations `u + ε η u`. -/
theorem firstVariation_eq_zero {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : IsEntireLocalMinimizer f u)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ Ω) :
    (∫ x in Ω, fderiv ℝ f (acGrad Ω u x)
        (η x • acGrad Ω u x + outerProd (scalarGrad η x) (u x))) +
      ∫ x : Ω, η x.1 * recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u) = 0 := by
  have hge := firstVariation_ineq_of_eta hu hΩ hη hη_supp hη_sub
  have hge_neg := firstVariation_ineq_of_eta hu hΩ hη.neg hη_supp.neg
    (by simpa [tsupport_neg] using hη_sub)
  have hneg_eq :
      (∫ x in Ω, fderiv ℝ f (acGrad Ω u x)
          ((fun y ↦ -η y) x • acGrad Ω u x + outerProd (scalarGrad (fun y ↦ -η y) x) (u x))) +
        ∫ x : Ω, (fun y ↦ -η y) x.1 *
          recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u) =
      -((∫ x in Ω, fderiv ℝ f (acGrad Ω u x)
          (η x • acGrad Ω u x + outerProd (scalarGrad η x) (u x))) +
        ∫ x : Ω, η x.1 * recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u)) := by
    have hgrad_neg : ∀ x, scalarGrad (fun y ↦ -η y) x = -scalarGrad η x := fun x ↦ by
      ext j
      have hd_neg : HasFDerivAt (fun y ↦ -η y) (-fderiv ℝ η x) x :=
        ((hη.differentiable one_ne_zero) x).hasFDerivAt.neg
      rw [scalarGrad_apply, PiLp.neg_apply, scalarGrad_apply,
        hd_neg.differentiableAt.lineDeriv_eq_fderiv, hd_neg.fderiv,
        ((hη.differentiable one_ne_zero) x).lineDeriv_eq_fderiv]
      simp
    have hac_neg :
        (∫ x in Ω, fderiv ℝ f (acGrad Ω u x)
            ((fun y ↦ -η y) x • acGrad Ω u x + outerProd (scalarGrad (fun y ↦ -η y) x) (u x))) =
          -(∫ x in Ω, fderiv ℝ f (acGrad Ω u x)
              (η x • acGrad Ω u x + outerProd (scalarGrad η x) (u x))) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
      have hin : (fun y ↦ -η y) x • acGrad Ω u x +
          outerProd (scalarGrad (fun y ↦ -η y) x) (u x) =
          -(η x • acGrad Ω u x + outerProd (scalarGrad η x) (u x)) := by
        rw [hgrad_neg x, ← neg_one_smul ℝ (scalarGrad η x), outerProd_smul_left,
          neg_smul, neg_one_smul]
        abel
      rw [hin, ContinuousLinearMap.map_neg]
    have hsing_neg :
        (∫ x : Ω, (fun y ↦ -η y) x.1 * recessionIntegrand f (singularPolar Ω u x)
            ∂(singularGradVar Ω u)) =
          -(∫ x : Ω, η x.1 * recessionIntegrand f (singularPolar Ω u x)
              ∂(singularGradVar Ω u)) := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [neg_mul]
    rw [hac_neg, hsing_neg]
    ring
  change (∫ x in Ω, fderiv ℝ f (acGrad Ω u x)
      ((fun y ↦ -η y) x • acGrad Ω u x + outerProd (scalarGrad (fun y ↦ -η y) x) (u x))) +
    ∫ x : Ω, (fun y ↦ -η y) x.1 *
      recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u) ≥ 0 at hge_neg
  linarith

/-- **Equation `(2.2)` of Bildhauer–Fuchs (`arXiv:2610.14321`)**: Squared-cutoff first-variation
identity used to derive global Caccioppoli estimates on concentric balls. -/
theorem firstVariation_sq_eq_zero {N : ℕ}
    {f : Matrix (Fin 2) (Fin N) ℝ → ℝ} [hf : IsAdmissibleIntegrand f]
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : IsEntireLocalMinimizer f u)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (hη_supp : HasCompactSupport η) (hη_sub : tsupport η ⊆ Ω) :
    (∫ x in Ω, (η x) ^ 2 * fderiv ℝ f (acGrad Ω u x) (acGrad Ω u x)) +
      ∫ x : Ω, (η x.1) ^ 2 *
        recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u) =
      -2 * ∫ x in Ω, η x * fderiv ℝ f (acGrad Ω u x) (outerProd (scalarGrad η x) (u x)) := by
  have h1 := firstVariation_eq_zero hu hΩ (hη.mul hη) hη_supp.mul_left
    (tsupport_mul_subset_left.trans hη_sub)
  have hu_loc := hu.memBVLoc Ω hΩ
  obtain ⟨hu_int, _⟩ := MeasureTheory.hasDistributionalDeriv_def.1 hu_loc.hasDistributionalDeriv
  obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hη_supp
  have hCη_nn : 0 ≤ Cη := (norm_nonneg (η 0)).trans (hCη 0)
  obtain ⟨A, hA, hfd⟩ := hf.norm_fderiv_le
  have hint_main : IntegrableOn
      (fun x ↦ (η x) ^ 2 * fderiv ℝ f (acGrad Ω u x) (acGrad Ω u x)) Ω volume := by
    refine ((integrableOn_acGrad Ω u).norm.const_mul (Cη ^ 2 * A)).mono' ?_
      (ae_of_all _ fun x ↦ ?_)
    · refine ((hη.continuous.pow 2).aestronglyMeasurable).mul ?_
      exact continuous_fderiv_apply_pair.comp_aestronglyMeasurable
        ((measurable_acGrad Ω u).aestronglyMeasurable.prodMk
          (measurable_acGrad Ω u).aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have h1_le : |η x| ^ 2 * |fderiv ℝ f (acGrad Ω u x) (acGrad Ω u x)| ≤
          Cη ^ 2 * (‖fderiv ℝ f (acGrad Ω u x)‖ * ‖acGrad Ω u x‖) := by
        refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hCη x) 2) ?_
          (abs_nonneg _) (sq_nonneg Cη)
        rw [← Real.norm_eq_abs]
        exact ContinuousLinearMap.le_opNorm _ _
      have h2_le : Cη ^ 2 * (‖fderiv ℝ f (acGrad Ω u x)‖ * ‖acGrad Ω u x‖) ≤
          Cη ^ 2 * (A * ‖acGrad Ω u x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hfd _) (norm_nonneg _)) (sq_nonneg Cη)
      exact (h1_le.trans h2_le).trans_eq (by ring)
  have hint_out : IntegrableOn
      (fun x ↦ η x * fderiv ℝ f (acGrad Ω u x) (outerProd (scalarGrad η x) (u x))) Ω volume := by
    obtain ⟨Cfd, hCfd⟩ :=
      (hη.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hη_supp.fderiv ℝ)
    have hCfd_nn : 0 ≤ Cfd := (norm_nonneg (fderiv ℝ η 0)).trans (hCfd 0)
    refine (hu_int.norm.const_mul (2 * Cη * Cfd * A)).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · refine hη.continuous.aestronglyMeasurable.mul ?_
      refine continuous_fderiv_apply_pair.comp_aestronglyMeasurable
        ((measurable_acGrad Ω u).aestronglyMeasurable.prodMk ?_)
      exact Continuous.comp_aestronglyMeasurable
        (g := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin N) ↦ outerProd p.1 p.2)
        continuous_outerProd
        ((continuous_scalarGrad hη).aestronglyMeasurable.prodMk hu_int.aestronglyMeasurable)
    · have hd : DifferentiableAt ℝ η x := (hη.differentiable one_ne_zero) x
      rw [norm_mul, Real.norm_eq_abs]
      have h1_le : ‖fderiv ℝ f (acGrad Ω u x) (outerProd (scalarGrad η x) (u x))‖ ≤
          2 * Cfd * A * ‖u x‖ := by
        calc ‖fderiv ℝ f (acGrad Ω u x) (outerProd (scalarGrad η x) (u x))‖
            ≤ ‖fderiv ℝ f (acGrad Ω u x)‖ * ‖outerProd (scalarGrad η x) (u x)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ A * (Real.sqrt 2 * ‖scalarGrad η x‖ * ‖u x‖) :=
              mul_le_mul (hfd _) (norm_outerProd_le _ _) (norm_nonneg _) hA.le
          _ ≤ A * (Real.sqrt 2 * (Real.sqrt 2 * ‖fderiv ℝ η x‖) * ‖u x‖) := by
              gcongr
              exact norm_scalarGrad_le hd
          _ ≤ A * (Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖u x‖) := by
              gcongr
              exact hCfd x
          _ = 2 * Cfd * A * ‖u x‖ := by
              calc A * (Real.sqrt 2 * (Real.sqrt 2 * Cfd) * ‖u x‖)
                  = A * ((Real.sqrt 2 * Real.sqrt 2) * Cfd * ‖u x‖) := by ring
                _ = A * (2 * Cfd * ‖u x‖) := by rw [Real.mul_self_sqrt (by norm_num)]
                _ = 2 * Cfd * A * ‖u x‖ := by ring
      calc |η x| * ‖fderiv ℝ f (acGrad Ω u x) (outerProd (scalarGrad η x) (u x))‖
          ≤ Cη * (2 * Cfd * A * ‖u x‖) :=
            mul_le_mul (hCη x) h1_le (norm_nonneg _) hCη_nn
        _ = 2 * Cη * Cfd * A * ‖u x‖ := by ring
  have hsplit :
      (∫ x in Ω, fderiv ℝ f (acGrad Ω u x)
          ((fun y ↦ η y * η y) x • acGrad Ω u x +
            outerProd (scalarGrad (fun y ↦ η y * η y) x) (u x))) =
        (∫ x in Ω, (η x) ^ 2 * fderiv ℝ f (acGrad Ω u x) (acGrad Ω u x)) +
          2 * ∫ x in Ω, η x * fderiv ℝ f (acGrad Ω u x)
            (outerProd (scalarGrad η x) (u x)) := by
    have h2 : (2 : ℝ) * (∫ x in Ω, η x * fderiv ℝ f (acGrad Ω u x)
        (outerProd (scalarGrad η x) (u x))) =
        ∫ x in Ω, (2 : ℝ) • (η x * fderiv ℝ f (acGrad Ω u x)
          (outerProd (scalarGrad η x) (u x))) :=
      (integral_smul (2 : ℝ)
        (fun x ↦ η x * fderiv ℝ f (acGrad Ω u x) (outerProd (scalarGrad η x) (u x)))).symm
    have hadd := integral_add hint_main (hint_out.smul (2 : ℝ))
    rw [h2]
    refine (setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_).trans hadd
    have hsq_eq : (fun y ↦ η y * η y) = fun y ↦ η y ^ 2 := funext fun y ↦ (sq (η y)).symm
    simp only [Pi.smul_apply]
    rw [hsq_eq, scalarGrad_sq hη x, outerProd_smul_left, ContinuousLinearMap.map_add,
      ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hsing_eq :
      (∫ x : Ω, (fun y ↦ η y * η y) x.1 *
          recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u)) =
        ∫ x : Ω, (η x.1) ^ 2 *
          recessionIntegrand f (singularPolar Ω u x) ∂(singularGradVar Ω u) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  rw [hsplit, hsing_eq] at h1
  linarith

end EulerLagrange

end Papers.arxiv_2610_14321

end

end
