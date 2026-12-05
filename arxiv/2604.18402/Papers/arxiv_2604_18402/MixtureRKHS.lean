module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Othmane Aboussaad, Adam Miraoui, Boumediene Hamzi, and Houman Owhadi, "Adaptive Kernel Selection for
Kernelized Diffusion Maps", arXiv:2604.18402 (v1), https://arxiv.org/abs/2604.18402v1, published in
Physica A: Statistical Mechanics and its Applications 700 (2026) 131853,
https://doi.org/10.1016/j.physa.2026.131853. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.PositiveDefinite.KernelOperations

/-!
# Convex Kernel Mixtures and Infimal Convolution RKHS Geometry

This module formalizes the probability simplex parametrization, positive definiteness of convex
kernel mixtures, and the reproducing kernel Hilbert space (RKHS) structure and infimal convolution
norm of a convex mixture of positive-definite kernels for Kernelized Diffusion Maps.

## Main declarations

* `KernelizedDiffusionMaps.simplex`, `KernelizedDiffusionMaps.simplex_nonempty`,
  `KernelizedDiffusionMaps.isClosed_simplex`, `KernelizedDiffusionMaps.isCompact_simplex`,
  `KernelizedDiffusionMaps.l1_sub_le_two_of_mem_simplex`:
  the probability simplex `Δ_L ⊂ ℝ^L`, compactness, and `ℓ₁` diameter bound.
* `KernelizedDiffusionMaps.softmax`, `KernelizedDiffusionMaps.softmax_mem_simplex`,
  `KernelizedDiffusionMaps.continuous_softmax`:
  smooth softmax parametrization of the simplex.
* `KernelizedDiffusionMaps.mixtureFloor`, `KernelizedDiffusionMaps.mixtureFloor_mem_simplex`,
  `KernelizedDiffusionMaps.mixtureFloor_pos`, `KernelizedDiffusionMaps.continuous_mixtureFloor`:
  floor-regularized mixture weights preventing weight collapse.
* `KernelizedDiffusionMaps.IsPDKernel`, `KernelizedDiffusionMaps.IsPDKernel.posSemidef_gram`,
  `KernelizedDiffusionMaps.isPDKernel_of_rkhs`, `KernelizedDiffusionMaps.mixtureKernel`,
  `KernelizedDiffusionMaps.isPDKernel_mixtureKernel_of_nonneg`,
  `KernelizedDiffusionMaps.isPDKernel_mixtureKernel`,
  `KernelizedDiffusionMaps.posSemidef_gram_mixtureKernel`:
  positive-definite kernels, Gram matrix semidefiniteness, and closure under convex mixtures.
* `KernelizedDiffusionMaps.ComponentSpace`, `KernelizedDiffusionMaps.DirectSumRKHS`,
  `KernelizedDiffusionMaps.sumEvalCLM`, `KernelizedDiffusionMaps.sumKer`,
  `KernelizedDiffusionMaps.MixtureRKHS`, `KernelizedDiffusionMaps.instRKHSMixtureRKHS`,
  `KernelizedDiffusionMaps.kerFun_mixtureRKHS_eq_mk`,
  `KernelizedDiffusionMaps.kernel_mixtureRKHS`, `KernelizedDiffusionMaps.kernel_mixtureRKHS_op`,
  `KernelizedDiffusionMaps.exists_coe_eq_mixtureRKHS_iff`,
  `KernelizedDiffusionMaps.rkhs_mixture_norm_le`,
  `KernelizedDiffusionMaps.rkhs_mixture_norm_sq`,
  `KernelizedDiffusionMaps.rkhs_mixture_norm_sq_of_pos`:
  quotient construction of the mixture RKHS `ℋ_{k_β}`, its reproducing kernel `k_β`, function
  membership, and the infimal convolution squared-norm characterization.

## Source correspondence

* `main_19042026.tex`:
  - `\label{eq:kernel-mixture}`, `\label{eq:kernel-mixture-bg}`:
    `KernelizedDiffusionMaps.simplex`, `KernelizedDiffusionMaps.mixtureKernel`.
  - `\label{eq:softmax}`: `KernelizedDiffusionMaps.softmax`.
  - `\label{app:impl}` (mixture floor): `KernelizedDiffusionMaps.mixtureFloor`.
  - `\label{prop:pd-mixture}`, `\label{app:pd-mixture-proof}`:
    `KernelizedDiffusionMaps.IsPDKernel`, `KernelizedDiffusionMaps.isPDKernel_mixtureKernel`,
    `KernelizedDiffusionMaps.posSemidef_gram_mixtureKernel`.
  - `\label{eq:rkhs-mixture-norm}`,
    `\label{app:rkhs-mixture-proof}`:
    `KernelizedDiffusionMaps.ComponentSpace`, `KernelizedDiffusionMaps.DirectSumRKHS`,
    `KernelizedDiffusionMaps.sumEvalCLM`, `KernelizedDiffusionMaps.sumKer`,
    `KernelizedDiffusionMaps.MixtureRKHS`, `KernelizedDiffusionMaps.instRKHSMixtureRKHS`,
    `KernelizedDiffusionMaps.kernel_mixtureRKHS`,
    `KernelizedDiffusionMaps.rkhs_mixture_norm_le`,
    `KernelizedDiffusionMaps.rkhs_mixture_norm_sq`,
    `KernelizedDiffusionMaps.rkhs_mixture_norm_sq_of_pos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace KernelizedDiffusionMaps

/-! ### 1. Probability Simplex, Softmax, and Mixture Floor -/

section Simplex

/-- The standard probability simplex `Δ_L ⊂ ℝ^L` of nonnegative weights summing to `1`. -/
def simplex (L : ℕ) : Set (Fin L → ℝ) :=
  {β | (∀ ℓ, 0 ≤ β ℓ) ∧ ∑ ℓ, β ℓ = 1}

/-- Unfolding equation for `simplex`. -/
theorem simplex_def (L : ℕ) :
    simplex L = {β | (∀ ℓ, 0 ≤ β ℓ) ∧ ∑ ℓ, β ℓ = 1} := rfl

/-- Membership characterization for `simplex L`. -/
@[simp, grind =]
theorem mem_simplex_iff {L : ℕ} {β : Fin L → ℝ} :
    β ∈ simplex L ↔ (∀ ℓ, 0 ≤ β ℓ) ∧ ∑ ℓ, β ℓ = 1 := Iff.rfl

/-- Every coordinate of `β ∈ simplex L` is nonnegative. -/
theorem nonneg_of_mem_simplex {L : ℕ} {β : Fin L → ℝ} (hβ : β ∈ simplex L) (ℓ : Fin L) :
    0 ≤ β ℓ :=
  hβ.1 ℓ

/-- The coordinates of `β ∈ simplex L` sum to `1`. -/
theorem sum_eq_one_of_mem_simplex {L : ℕ} {β : Fin L → ℝ} (hβ : β ∈ simplex L) :
    ∑ ℓ, β ℓ = 1 :=
  hβ.2

/-- Every coordinate of `β ∈ simplex L` is at most `1`. -/
theorem le_one_of_mem_simplex {L : ℕ} {β : Fin L → ℝ} (hβ : β ∈ simplex L) (ℓ : Fin L) :
    β ℓ ≤ 1 := by
  calc β ℓ ≤ ∑ m, β m :=
      Finset.single_le_sum (fun m _ ↦ hβ.1 m) (Finset.mem_univ ℓ)
    _ = 1 := hβ.2

/-- When `Fin L` is nonempty, `simplex L` is nonempty. -/
theorem simplex_nonempty {L : ℕ} [Nonempty (Fin L)] : (simplex L).Nonempty := by
  obtain ⟨ℓ₀⟩ := ‹Nonempty (Fin L)›
  refine ⟨Pi.single ℓ₀ 1, fun ℓ ↦ ?_, by simp⟩
  by_cases h : ℓ = ℓ₀
  · subst h; simp
  · simp [h]

/-- The probability simplex `simplex L` is closed in `Fin L → ℝ`. -/
theorem isClosed_simplex (L : ℕ) : IsClosed (simplex L) := by
  have heq : simplex L = (⋂ ℓ : Fin L, {β : Fin L → ℝ | 0 ≤ β ℓ}) ∩
      {β : Fin L → ℝ | ∑ ℓ, β ℓ = 1} := by
    ext β
    simp
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun ℓ ↦ ?_) ?_
  · exact isClosed_le continuous_const (continuous_apply ℓ)
  · exact isClosed_eq (continuous_finsetSum _ fun ℓ _ ↦ continuous_apply ℓ) continuous_const

/-- The probability simplex `simplex L` is compact in `Fin L → ℝ`. -/
theorem isCompact_simplex (L : ℕ) : IsCompact (simplex L) :=
  IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) (isClosed_simplex L)
    fun _ hβ ℓ _ ↦ ⟨hβ.1 ℓ, le_one_of_mem_simplex hβ ℓ⟩

/-- Any two points `β, β' ∈ simplex L` satisfy the `ℓ₁` diameter bound `∑ ℓ, |β ℓ - β' ℓ| ≤ 2`. -/
theorem l1_sub_le_two_of_mem_simplex {L : ℕ} {β β' : Fin L → ℝ}
    (hβ : β ∈ simplex L) (hβ' : β' ∈ simplex L) :
    ∑ ℓ, |β ℓ - β' ℓ| ≤ 2 := by
  calc ∑ ℓ, |β ℓ - β' ℓ|
      ≤ ∑ ℓ, (β ℓ + β' ℓ) := Finset.sum_le_sum fun ℓ _ ↦ by
        calc |β ℓ - β' ℓ| ≤ |β ℓ| + |β' ℓ| := abs_sub _ _
          _ = β ℓ + β' ℓ := by rw [abs_of_nonneg (hβ.1 ℓ), abs_of_nonneg (hβ'.1 ℓ)]
    _ = (∑ ℓ, β ℓ) + (∑ ℓ, β' ℓ) := Finset.sum_add_distrib
    _ = 2 := by rw [hβ.2, hβ'.2]; norm_num

/-- Softmax map `ℝ^L → ℝ^L` sending unconstrained logits `u` to normalized exponential weights. -/
def softmax {L : ℕ} (u : Fin L → ℝ) (ℓ : Fin L) : ℝ :=
  Real.exp (u ℓ) / ∑ m, Real.exp (u m)

/-- Unfolding equation for `softmax`. -/
theorem softmax_def {L : ℕ} (u : Fin L → ℝ) (ℓ : Fin L) :
    softmax u ℓ = Real.exp (u ℓ) / ∑ m, Real.exp (u m) := rfl

/-- Every coordinate of `softmax u` is strictly positive. -/
theorem softmax_pos {L : ℕ} (u : Fin L → ℝ) (ℓ : Fin L) : 0 < softmax u ℓ :=
  div_pos (Real.exp_pos (u ℓ))
    (Finset.sum_pos (fun m _ ↦ Real.exp_pos (u m)) ⟨ℓ, Finset.mem_univ ℓ⟩)

/-- Every coordinate of `softmax u` is nonnegative. -/
theorem softmax_nonneg {L : ℕ} (u : Fin L → ℝ) (ℓ : Fin L) : 0 ≤ softmax u ℓ :=
  (softmax_pos u ℓ).le

/-- When `Fin L` is nonempty, the coordinates of `softmax u` sum to `1`. -/
theorem sum_softmax_eq_one {L : ℕ} [Nonempty (Fin L)] (u : Fin L → ℝ) :
    ∑ ℓ, softmax u ℓ = 1 := by
  simp only [softmax_def, ← Finset.sum_div]
  exact div_self (ne_of_gt (Finset.sum_pos (fun m _ ↦ Real.exp_pos (u m)) Finset.univ_nonempty))

/-- When `Fin L` is nonempty, `softmax u` belongs to `simplex L`. -/
theorem softmax_mem_simplex {L : ℕ} [Nonempty (Fin L)] (u : Fin L → ℝ) :
    softmax u ∈ simplex L :=
  ⟨softmax_nonneg u, sum_softmax_eq_one u⟩

/-- The softmax map `u ↦ softmax u` is continuous on `Fin L → ℝ`. -/
theorem continuous_softmax {L : ℕ} : Continuous (softmax (L := L)) := by
  refine continuous_pi fun ℓ ↦ ?_
  refine Continuous.div (Real.continuous_exp.comp (continuous_apply ℓ))
    (continuous_finsetSum _ fun m _ ↦ Real.continuous_exp.comp (continuous_apply m)) fun u ↦ ?_
  exact ne_of_gt (Finset.sum_pos (fun m _ ↦ Real.exp_pos (u m)) ⟨ℓ, Finset.mem_univ ℓ⟩)

/-- Floor-regularized mixture weights `(1 - τ) * β ℓ + τ / L` preventing weight collapse. -/
def mixtureFloor {L : ℕ} (τ : ℝ) (β : Fin L → ℝ) (ℓ : Fin L) : ℝ :=
  (1 - τ) * β ℓ + τ / (L : ℝ)

/-- Unfolding equation for `mixtureFloor`. -/
theorem mixtureFloor_def {L : ℕ} (τ : ℝ) (β : Fin L → ℝ) (ℓ : Fin L) :
    mixtureFloor τ β ℓ = (1 - τ) * β ℓ + τ / (L : ℝ) := rfl

/-- For `L ≠ 0`, `0 ≤ τ ≤ 1`, and `β ∈ simplex L`, `mixtureFloor τ β` lies in `simplex L`. -/
theorem mixtureFloor_mem_simplex {L : ℕ} [NeZero L] {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {β : Fin L → ℝ} (hβ : β ∈ simplex L) :
    mixtureFloor τ β ∈ simplex L := by
  refine ⟨fun ℓ ↦ ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hτ1) (hβ.1 ℓ))
      (div_nonneg hτ0 (Nat.cast_nonneg L))
  · simp only [mixtureFloor_def, Finset.sum_add_distrib, ← Finset.mul_sum, hβ.2, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    rw [mul_div_cancel₀ _ hL]
    ring

/-- For `L ≠ 0`, `0 < τ ≤ 1`, and `β ∈ simplex L`, every coordinate of `mixtureFloor τ β` is
strictly positive. -/
theorem mixtureFloor_pos {L : ℕ} [NeZero L] {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {β : Fin L → ℝ} (hβ : β ∈ simplex L) (ℓ : Fin L) :
    0 < mixtureFloor τ β ℓ := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hτ1) (hβ.1 ℓ)) (div_pos hτ0 hL)

/-- For fixed `τ : ℝ`, the floor-regularization map `β ↦ mixtureFloor τ β` is continuous. -/
theorem continuous_mixtureFloor {L : ℕ} (τ : ℝ) : Continuous (mixtureFloor (L := L) τ) :=
  continuous_pi fun ℓ ↦ (continuous_const.mul (continuous_apply ℓ)).add continuous_const

end Simplex

/-! ### 2. Mixture Kernel and Positive Definiteness -/

section PositiveDefinite

/-- A real-valued kernel `k : X → X → ℝ` is positive definite (positive semidefinite on all
finite point configurations) if it is symmetric and its finite Gram quadratic forms are
nonnegative. -/
def IsPDKernel {X : Type*} (k : X → X → ℝ) : Prop :=
  (∀ x y, k x y = k y x) ∧
    ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * k (x i) (x j)

/-- Unfolding equation for `IsPDKernel`. -/
theorem isPDKernel_def {X : Type*} (k : X → X → ℝ) :
    IsPDKernel k =
      ((∀ x y, k x y = k y x) ∧
        ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
          0 ≤ ∑ i, ∑ j, c i * c j * k (x i) (x j)) := rfl

/-- Characterization of `IsPDKernel k` by symmetry and nonnegativity of finite quadratic forms. -/
@[simp, grind =]
theorem isPDKernel_iff {X : Type*} (k : X → X → ℝ) :
    IsPDKernel k ↔
      (∀ x y, k x y = k y x) ∧
        ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
          0 ≤ ∑ i, ∑ j, c i * c j * k (x i) (x j) := Iff.rfl

/-- Symmetry of a positive-definite kernel. -/
theorem IsPDKernel.symm {X : Type*} {k : X → X → ℝ} (hk : IsPDKernel k) (x y : X) :
    k x y = k y x :=
  hk.1 x y

/-- Nonnegativity of finite quadratic forms for a positive-definite kernel. -/
theorem IsPDKernel.quadForm_nonneg {X : Type*} {k : X → X → ℝ} (hk : IsPDKernel k)
    (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * k (x i) (x j) :=
  hk.2 n x c

/-- Every finite sample Gram matrix `(k (x i) (x j))_{i, j}` of a positive-definite kernel `k`
is positive semidefinite. -/
theorem IsPDKernel.posSemidef_gram {X : Type*} {k : X → X → ℝ} (hk : IsPDKernel k)
    {n : ℕ} (x : Fin n → X) :
    Matrix.PosSemidef (Matrix.of fun i j ↦ k (x i) (x j)) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hk.1 (x j) (x i)]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    have hsum : ∑ i, ∑ j, c i * (k (x i) (x j) * c j) =
        ∑ i, ∑ j, c i * c j * k (x i) (x j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    exact hk.2 n x c

/-- The scalar reproducing kernel `(x, y) ↦ RKHS.kernel H x y 1` of any real RKHS `H` satisfies
`IsPDKernel`. -/
theorem isPDKernel_of_rkhs {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] :
    IsPDKernel (fun x y ↦ RKHS.kernel H x y 1) := by
  have hpsd : Matrix.PosSemidef (fun x y : X ↦ RKHS.kernel H x y 1) :=
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := H) fun _ _ ↦ rfl).1
  refine ⟨fun x y ↦ ?_, fun n x c ↦ ?_⟩
  · have hh := congrFun (congrFun hpsd.isHermitian.eq y) x
    change star ((RKHS.kernel H x y) 1) = (RKHS.kernel H y x) 1 at hh
    rwa [star_trivial] at hh
  · have hsub : (Matrix.of fun i j : Fin n ↦ RKHS.kernel H (x i) (x j) 1).PosSemidef :=
      hpsd.submatrix x
    have hquad := hsub.dotProduct_mulVec_nonneg c
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum] at hquad
    have hsum : ∑ i, ∑ j, c i * (RKHS.kernel H (x i) (x j) 1 * c j) =
        ∑ i, ∑ j, c i * c j * RKHS.kernel H (x i) (x j) 1 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rwa [← hsum]

/-- Linear/convex mixture kernel `k_β(x, y) = ∑ ℓ, β ℓ * k ℓ x y`. -/
def mixtureKernel {X : Type*} {L : ℕ} (k : Fin L → X → X → ℝ) (β : Fin L → ℝ) (x y : X) : ℝ :=
  ∑ ℓ, β ℓ * k ℓ x y

/-- Unfolding equation for `mixtureKernel`. -/
theorem mixtureKernel_def {X : Type*} {L : ℕ} (k : Fin L → X → X → ℝ) (β : Fin L → ℝ)
    (x y : X) :
    mixtureKernel k β x y = ∑ ℓ, β ℓ * k ℓ x y := rfl

/-- Any nonnegative linear combination of positive-definite kernels is positive definite. -/
theorem isPDKernel_mixtureKernel_of_nonneg {X : Type*} {L : ℕ} {k : Fin L → X → X → ℝ}
    (hk : ∀ ℓ, IsPDKernel (k ℓ)) {β : Fin L → ℝ} (hβ : ∀ ℓ, 0 ≤ β ℓ) :
    IsPDKernel (mixtureKernel k β) := by
  refine ⟨fun x y ↦ ?_, fun n x c ↦ ?_⟩
  · exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [(hk ℓ).1 x y]
  · calc ∑ i, ∑ j, c i * c j * (∑ ℓ, β ℓ * k ℓ (x i) (x j))
        = ∑ i, ∑ j, ∑ ℓ, β ℓ * (c i * c j * k ℓ (x i) (x j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
      _ = ∑ ℓ, ∑ i, ∑ j, β ℓ * (c i * c j * k ℓ (x i) (x j)) := by
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      _ = ∑ ℓ, β ℓ * ∑ i, ∑ j, c i * c j * k ℓ (x i) (x j) := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          simp only [Finset.mul_sum]
      _ ≥ 0 := Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hβ ℓ) ((hk ℓ).2 n x c)

/-- If each `k ℓ` is positive definite and `β ∈ simplex L`, then `mixtureKernel k β` is positive
definite. -/
theorem isPDKernel_mixtureKernel {X : Type*} {L : ℕ} {k : Fin L → X → X → ℝ}
    (hk : ∀ ℓ, IsPDKernel (k ℓ)) {β : Fin L → ℝ} (hβ : β ∈ simplex L) :
    IsPDKernel (mixtureKernel k β) :=
  isPDKernel_mixtureKernel_of_nonneg hk hβ.1

/-- For positive-definite kernels `k ℓ` and `β ∈ simplex L`, every finite sample Gram matrix of
`mixtureKernel k β` is positive semidefinite. -/
theorem posSemidef_gram_mixtureKernel {X : Type*} {L : ℕ} {k : Fin L → X → X → ℝ}
    (hk : ∀ ℓ, IsPDKernel (k ℓ)) {β : Fin L → ℝ} (hβ : β ∈ simplex L)
    {n : ℕ} (x : Fin n → X) :
    Matrix.PosSemidef (Matrix.of fun i j ↦ mixtureKernel k β (x i) (x j)) :=
  (isPDKernel_mixtureKernel hk hβ).posSemidef_gram x

end PositiveDefinite

/-! ### 3. RKHS of a Convex Mixture and Infimal Convolution Norm -/

section MixtureRKHS

variable {L : ℕ} {X : Type*} (H : Fin L → Type*)
  [∀ ℓ, NormedAddCommGroup (H ℓ)] [∀ ℓ, InnerProductSpace ℝ (H ℓ)]
  [∀ ℓ, CompleteSpace (H ℓ)] [∀ ℓ, RKHS ℝ (H ℓ) X ℝ]

/-- Weighted component RKHS `(√β_ℓ) • H_ℓ` associated with weight `β ℓ` and base RKHS `H ℓ`. -/
abbrev ComponentSpace (β : Fin L → ℝ) (ℓ : Fin L) :=
  RKHS.MulSpace (fun _ : X ↦ Real.sqrt (β ℓ)) (H ℓ)

/-- Hilbert direct sum `⨁_ℓ (√β_ℓ) • H_ℓ` equipped with the `L²` product inner product. -/
abbrev DirectSumRKHS (β : Fin L → ℝ) :=
  PiLp 2 (fun ℓ : Fin L ↦ ComponentSpace H β ℓ)

/-- Continuous linear summation operator `DirectSumRKHS H β →L[ℝ] (X → ℝ)` mapping `g` to
`x ↦ ∑ ℓ, (g ℓ : ComponentSpace H β ℓ) x`. -/
def sumEvalCLM (β : Fin L → ℝ) : DirectSumRKHS H β →L[ℝ] (X → ℝ) :=
  ∑ ℓ : Fin L,
    (RKHS.coeCLM (H := ComponentSpace H β ℓ) ℝ).comp
      (PiLp.proj 2 (fun ℓ ↦ ComponentSpace H β ℓ) ℓ)

/-- Unfolding equation for `sumEvalCLM`. -/
theorem sumEvalCLM_def (β : Fin L → ℝ) :
    sumEvalCLM H β =
      ∑ ℓ : Fin L,
        (RKHS.coeCLM (H := ComponentSpace H β ℓ) ℝ).comp
          (PiLp.proj 2 (fun ℓ ↦ ComponentSpace H β ℓ) ℓ) := rfl

variable {H} in
/-- Evaluating `sumEvalCLM H β g` at `x` sums the component function values `g ℓ x`. -/
@[simp, grind =]
theorem sumEvalCLM_apply (β : Fin L → ℝ) (g : DirectSumRKHS H β) (x : X) :
    sumEvalCLM H β g x = ∑ ℓ, (g ℓ : ComponentSpace H β ℓ) x := by
  simp [sumEvalCLM_def, sum_apply, Finset.sum_apply]

/-- Nullspace `(sumEvalCLM H β).ker` of tuples in `DirectSumRKHS H β` whose pointwise sum
vanishes. -/
def sumKer (β : Fin L → ℝ) : Submodule ℝ (DirectSumRKHS H β) :=
  (sumEvalCLM H β).ker

/-- Unfolding equation for `sumKer`. -/
theorem sumKer_def (β : Fin L → ℝ) :
    sumKer H β = (sumEvalCLM H β).ker := rfl

variable {H} in
/-- Membership characterization for `sumKer H β`. -/
@[simp, grind =]
theorem mem_sumKer_iff {β : Fin L → ℝ} {g : DirectSumRKHS H β} :
    g ∈ sumKer H β ↔ ∀ x, ∑ ℓ, (g ℓ : ComponentSpace H β ℓ) x = 0 := by
  simp [sumKer_def, LinearMap.mem_ker, funext_iff]

/-- The summation nullspace `sumKer H β` is closed in `DirectSumRKHS H β`. -/
instance instIsClosedSumKer (β : Fin L → ℝ) : IsClosed (sumKer H β : Set (DirectSumRKHS H β)) :=
  (sumEvalCLM H β).isClosed_ker

/-- Quotient RKHS `DirectSumRKHS H β ⧸ sumKer H β` realizing the convex kernel mixture `k_β`. -/
abbrev MixtureRKHS (β : Fin L → ℝ) :=
  DirectSumRKHS H β ⧸ sumKer H β

/-- Reproducing kernel Hilbert space structure on `MixtureRKHS H β` over `X → ℝ`. -/
instance instRKHSMixtureRKHS (β : Fin L → ℝ) : RKHS ℝ (MixtureRKHS H β) X ℝ where
  coeCLM := (sumKer H β).liftQL (sumEvalCLM H β) (by rw [sumKer_def])
  coeCLM_injective := fun f g hfg ↦ by
    refine (Function.Injective.eq_iff ?_).mp hfg
    change Function.Injective ⇑((sumKer H β).liftQ (sumEvalCLM H β).toLinearMap _)
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ (by rw [sumKer_def])

variable {H} in
/-- Evaluating `[g] : MixtureRKHS H β` at `x` sums the component evaluations `g ℓ x`. -/
@[simp]
theorem mixtureRKHS_mk_apply {β : Fin L → ℝ} (g : DirectSumRKHS H β) (x : X) :
    (Submodule.Quotient.mk g : MixtureRKHS H β) x =
      ∑ ℓ, (g ℓ : ComponentSpace H β ℓ) x := by
  change (RKHS.coeCLM ℝ (Submodule.Quotient.mk g : MixtureRKHS H β)) x =
    ∑ ℓ, (g ℓ : ComponentSpace H β ℓ) x
  change ((sumKer H β).liftQL (sumEvalCLM H β) (by rw [sumKer_def])
    (Submodule.Quotient.mk g)) x = ∑ ℓ, (g ℓ : ComponentSpace H β ℓ) x
  exact sumEvalCLM_apply β g x

/-- Reproducing kernel vectors in `MixtureRKHS H β` are quotient classes of component kernel
vectors `ℓ ↦ RKHS.kerFun (ComponentSpace H β ℓ) x v`. -/
theorem kerFun_mixtureRKHS_eq_mk (β : Fin L → ℝ) (x : X) (v : ℝ) :
    RKHS.kerFun (MixtureRKHS H β) x v =
      Submodule.Quotient.mk
        (WithLp.toLp 2 fun ℓ ↦ RKHS.kerFun (ComponentSpace H β ℓ) x v) := by
  let w : DirectSumRKHS H β :=
    WithLp.toLp 2 fun ℓ ↦ RKHS.kerFun (ComponentSpace H β ℓ) x v
  have hadj : (ContinuousLinearMap.proj x ∘L sumEvalCLM H β).adjoint v = w := by
    rw [ext_iff_inner_right (𝕜 := ℝ)]
    intro g
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, sumEvalCLM_apply, inner_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    change ⟪v, (g ℓ : ComponentSpace H β ℓ) x⟫_ℝ =
      ⟪RKHS.kerFun (ComponentSpace H β ℓ) x v, g ℓ⟫_ℝ
    exact (RKHS.kerFun_inner x v (g ℓ)).symm
  have hcoe : ∀ g : DirectSumRKHS H β,
      ⇑(Submodule.Quotient.mk g : MixtureRKHS H β) = sumEvalCLM H β g := fun g ↦ by
    ext z
    rw [mixtureRKHS_mk_apply, sumEvalCLM_apply]
  rw [RKHS.quotient_kerFun_eq_mk (T := sumEvalCLM H β) (sumKer_def H β) hcoe x v, hadj]

/-- Scalar reproducing kernel identity for `MixtureRKHS`: when `β ℓ ≥ 0` for all `ℓ`, the kernel
of `MixtureRKHS H β` is `mixtureKernel (fun ℓ u v ↦ RKHS.kernel (H ℓ) u v 1) β`. -/
theorem kernel_mixtureRKHS {β : Fin L → ℝ} (hβ : ∀ ℓ, 0 ≤ β ℓ) (x y : X) :
    RKHS.kernel (MixtureRKHS H β) x y 1 =
      mixtureKernel (fun ℓ u v ↦ RKHS.kernel (H ℓ) u v 1) β x y := by
  rw [← RKHS.kerFun_apply, kerFun_mixtureRKHS_eq_mk H β y 1, mixtureRKHS_mk_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  change RKHS.kerFun (ComponentSpace H β ℓ) y 1 x = β ℓ * RKHS.kernel (H ℓ) x y 1
  rw [RKHS.kerFun_apply, RKHS.kernel_mulSpace, smul_apply, conj_trivial,
    Real.mul_self_sqrt (hβ ℓ), smul_eq_mul]

/-- Operator-level reproducing kernel identity for `MixtureRKHS` in `ℝ →L[ℝ] ℝ`. -/
theorem kernel_mixtureRKHS_op {β : Fin L → ℝ} (hβ : ∀ ℓ, 0 ≤ β ℓ) (x y : X) :
    RKHS.kernel (MixtureRKHS H β) x y = ∑ ℓ, β ℓ • RKHS.kernel (H ℓ) x y := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [← RKHS.kerFun_apply, kerFun_mixtureRKHS_eq_mk H β y v, mixtureRKHS_mk_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  change RKHS.kerFun (ComponentSpace H β ℓ) y v x = β ℓ * RKHS.kernel (H ℓ) x y v
  rw [RKHS.kerFun_apply, RKHS.kernel_mulSpace, smul_apply, conj_trivial,
    Real.mul_self_sqrt (hβ ℓ), smul_eq_mul]

variable {H}

private noncomputable def componentLift {β : Fin L → ℝ} (hβ : ∀ ℓ, 0 ≤ β ℓ) (ℓ : Fin L)
    (u : ComponentSpace H β ℓ) : H ℓ :=
  if h0 : β ℓ = 0 then 0
  else
    Real.sqrt (β ℓ) •
      (RKHS.mulSpaceEquivOfInjective (H := H ℓ) (α := fun _ : X ↦ Real.sqrt (β ℓ))
        (fun h hh ↦ RKHS.ext fun x ↦ by
          have hx := hh x
          rw [RKHS.coe_zero, Pi.zero_apply]
          have hpos : 0 < β ℓ := lt_of_le_of_ne (hβ ℓ) (Ne.symm h0)
          exact (smul_eq_zero.mp hx).resolve_left (ne_of_gt (Real.sqrt_pos.mpr hpos))) u)

private lemma componentLift_eq_zero {β : Fin L → ℝ} (hβ : ∀ ℓ, 0 ≤ β ℓ) {ℓ : Fin L}
    (h0 : β ℓ = 0) (u : ComponentSpace H β ℓ) :
    componentLift hβ ℓ u = 0 := by
  rw [componentLift]
  split_ifs
  rfl

private lemma componentLift_apply {β : Fin L → ℝ} (hβ : ∀ ℓ, 0 ≤ β ℓ) (ℓ : Fin L)
    (u : ComponentSpace H β ℓ) (x : X) :
    componentLift hβ ℓ u x = u x := by
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective (RKHS.mulKer (H ℓ) _) u
  rw [componentLift]
  split_ifs with h0
  · rw [RKHS.coe_zero, Pi.zero_apply, RKHS.mulSpace_mk_apply, h0, Real.sqrt_zero, zero_smul]
  · rw [RKHS.mulSpaceEquivOfInjective_mk, RKHS.coe_smul, Pi.smul_apply, RKHS.mulSpace_mk_apply]

private lemma norm_sq_componentLift_div {β : Fin L → ℝ} (hβ : ∀ ℓ, 0 ≤ β ℓ) (ℓ : Fin L)
    (u : ComponentSpace H β ℓ) :
    ‖componentLift hβ ℓ u‖ ^ 2 / β ℓ = ‖u‖ ^ 2 := by
  by_cases h0 : β ℓ = 0
  · have hu : u = 0 := RKHS.ext fun x ↦ by
      rw [← componentLift_apply hβ ℓ u x, componentLift_eq_zero hβ h0 u, RKHS.coe_zero,
        RKHS.coe_zero]
    rw [componentLift_eq_zero hβ h0 u, hu, norm_zero, norm_zero, zero_pow two_ne_zero, zero_div]
  · have hsqrt_nonneg : 0 ≤ Real.sqrt (β ℓ) := Real.sqrt_nonneg (β ℓ)
    have hnorm : ‖componentLift hβ ℓ u‖ = Real.sqrt (β ℓ) * ‖u‖ := by
      rw [componentLift]
      split_ifs
      rw [norm_smul, Real.norm_of_nonneg hsqrt_nonneg, LinearIsometryEquiv.norm_map]
    rw [hnorm, mul_pow, Real.sq_sqrt (hβ ℓ), mul_div_cancel_left₀ _ h0]

private noncomputable def coeffLift (β : Fin L → ℝ) (c : ∀ ℓ : Fin L, H ℓ) :
    DirectSumRKHS H β :=
  WithLp.toLp 2 fun ℓ ↦
    (Submodule.Quotient.mk ((Real.sqrt (β ℓ))⁻¹ • c ℓ) : ComponentSpace H β ℓ)

private lemma coeffLift_mk_apply {β : Fin L → ℝ} (hβ : ∀ ℓ, 0 ≤ β ℓ)
    {c : ∀ ℓ : Fin L, H ℓ} (hc0 : ∀ ℓ, β ℓ = 0 → c ℓ = 0) (x : X) :
    (Submodule.Quotient.mk (coeffLift β c) : MixtureRKHS H β) x = ∑ ℓ, c ℓ x := by
  rw [mixtureRKHS_mk_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  change (Submodule.Quotient.mk ((Real.sqrt (β ℓ))⁻¹ • c ℓ) : ComponentSpace H β ℓ) x = c ℓ x
  rw [RKHS.mulSpace_mk_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  by_cases h0 : β ℓ = 0
  · rw [hc0 ℓ h0, RKHS.coe_zero, Pi.zero_apply, mul_zero]
  · have hpos : 0 < β ℓ := lt_of_le_of_ne (hβ ℓ) (Ne.symm h0)
    rw [mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hpos)), one_mul]

/-- Function-space membership characterization for `MixtureRKHS H β`: when `β ℓ ≥ 0` for all `ℓ`,
a function `g : X → ℝ` belongs to `MixtureRKHS H β` if and only if `g = ∑ ℓ, c ℓ` for some
`c : ∀ ℓ, H ℓ` with `c ℓ = 0` whenever `β ℓ = 0`. -/
theorem exists_coe_eq_mixtureRKHS_iff {β : Fin L → ℝ} (hβ : ∀ ℓ, 0 ≤ β ℓ) {g : X → ℝ} :
    (∃ f : MixtureRKHS H β, ⇑f = g) ↔
      ∃ c : ∀ ℓ : Fin L, H ℓ,
        (∀ x, g x = ∑ ℓ, c ℓ x) ∧ (∀ ℓ, β ℓ = 0 → c ℓ = 0) := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (sumKer H β) f
    refine ⟨fun ℓ ↦ componentLift hβ ℓ (u ℓ), fun x ↦ ?_,
      fun ℓ h0 ↦ componentLift_eq_zero hβ h0 (u ℓ)⟩
    rw [mixtureRKHS_mk_apply]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (componentLift_apply hβ ℓ (u ℓ) x).symm
  · rintro ⟨c, hg, hc0⟩
    refine ⟨Submodule.Quotient.mk (coeffLift β c), funext fun x ↦ ?_⟩
    rw [coeffLift_mk_apply hβ hc0 x, hg x]

/-- Upper bound for the mixture RKHS norm: for any decomposition `f = ∑ ℓ, c ℓ` with `c ℓ = 0`
whenever `β ℓ = 0`, we have `‖f‖ ^ 2 ≤ ∑ ℓ, ‖c ℓ‖ ^ 2 / β ℓ`. -/
theorem rkhs_mixture_norm_le {β : Fin L → ℝ} (hβ : ∀ ℓ, 0 ≤ β ℓ) (f : MixtureRKHS H β)
    (c : ∀ ℓ : Fin L, H ℓ) (hf : ∀ x, f x = ∑ ℓ, c ℓ x)
    (hc0 : ∀ ℓ, β ℓ = 0 → c ℓ = 0) :
    ‖f‖ ^ 2 ≤ ∑ ℓ, ‖c ℓ‖ ^ 2 / β ℓ := by
  have hf_eq : f = Submodule.Quotient.mk (coeffLift β c) :=
    RKHS.ext fun x ↦ (hf x).trans (coeffLift_mk_apply hβ hc0 x).symm
  calc ‖f‖ ^ 2
      = ‖(Submodule.Quotient.mk (coeffLift β c) : MixtureRKHS H β)‖ ^ 2 := by rw [hf_eq]
    _ ≤ ‖coeffLift β c‖ ^ 2 := by
        gcongr
        exact Submodule.Quotient.norm_mk_le _ _
    _ = ∑ ℓ, ‖coeffLift β c ℓ‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ (coeffLift β c)
    _ ≤ ∑ ℓ, ‖c ℓ‖ ^ 2 / β ℓ := by
        refine Finset.sum_le_sum fun ℓ _ ↦ ?_
        by_cases h0 : β ℓ = 0
        · have hu0 : coeffLift β c ℓ = 0 := by
            change (Submodule.Quotient.mk ((Real.sqrt (β ℓ))⁻¹ • c ℓ) :
              ComponentSpace H β ℓ) = 0
            rw [hc0 ℓ h0, smul_zero, Submodule.Quotient.mk_zero]
          rw [hu0, norm_zero, zero_pow two_ne_zero]
          exact div_nonneg (sq_nonneg _) (hβ ℓ)
        · have hle : ‖coeffLift β c ℓ‖ ≤ ‖(Real.sqrt (β ℓ))⁻¹ • c ℓ‖ :=
            Submodule.Quotient.norm_mk_le _ _
          calc ‖coeffLift β c ℓ‖ ^ 2
              ≤ ‖(Real.sqrt (β ℓ))⁻¹ • c ℓ‖ ^ 2 := by gcongr
            _ = (Real.sqrt (β ℓ) ^ 2)⁻¹ * ‖c ℓ‖ ^ 2 := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (β ℓ))),
                  mul_pow, inv_pow]
            _ = ‖c ℓ‖ ^ 2 / β ℓ := by
                rw [Real.sq_sqrt (hβ ℓ), div_eq_inv_mul]

/-- **Infimal convolution RKHS norm identity**: for `β ℓ ≥ 0` and `f : MixtureRKHS H β`,
`‖f‖ ^ 2` equals the infimum of `∑ ℓ, ‖c ℓ‖ ^ 2 / β ℓ` over all decompositions `f = ∑ ℓ, c ℓ`
with `c ℓ ∈ H ℓ` and `c ℓ = 0` whenever `β ℓ = 0`. -/
theorem rkhs_mixture_norm_sq {β : Fin L → ℝ} (hβ : ∀ ℓ, 0 ≤ β ℓ) (f : MixtureRKHS H β) :
    ‖f‖ ^ 2 = sInf {r : ℝ |
      ∃ c : ∀ ℓ : Fin L, H ℓ,
        (∀ x, f x = ∑ ℓ, c ℓ x) ∧ (∀ ℓ, β ℓ = 0 → c ℓ = 0) ∧ r = ∑ ℓ, ‖c ℓ‖ ^ 2 / β ℓ} := by
  obtain ⟨g₀, rfl⟩ := Submodule.Quotient.mk_surjective (sumKer H β) f
  let p : DirectSumRKHS H β := (sumKer H β)ᗮ.starProjection g₀
  have hp_orth : p ∈ (sumKer H β)ᗮ := (sumKer H β)ᗮ.starProjection_apply_mem g₀
  have hmk : (Submodule.Quotient.mk g₀ : MixtureRKHS H β) = Submodule.Quotient.mk p := by
    rw [Submodule.Quotient.eq]
    have hmem := (sumKer H β)ᗮ.sub_starProjection_mem_orthogonal g₀
    rwa [Submodule.orthogonal_orthogonal] at hmem
  have hnorm_p : ‖(Submodule.Quotient.mk g₀ : MixtureRKHS H β)‖ = ‖p‖ := by
    rw [hmk, ← (sumKer H β).quotientEquivOrthogonal.norm_map,
      (sumKer H β).quotientEquivOrthogonal_mk p hp_orth]
    rfl
  let c : ∀ ℓ : Fin L, H ℓ := fun ℓ ↦ componentLift hβ ℓ (p ℓ)
  have hc_sum : ∀ x, (Submodule.Quotient.mk g₀ : MixtureRKHS H β) x = ∑ ℓ, c ℓ x := fun x ↦ by
    rw [hmk, mixtureRKHS_mk_apply]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (componentLift_apply hβ ℓ (p ℓ) x).symm
  have hc_zero : ∀ ℓ, β ℓ = 0 → c ℓ = 0 := fun ℓ h0 ↦ componentLift_eq_zero hβ h0 (p ℓ)
  have hc_norm : ‖(Submodule.Quotient.mk g₀ : MixtureRKHS H β)‖ ^ 2 = ∑ ℓ, ‖c ℓ‖ ^ 2 / β ℓ := by
    rw [hnorm_p, PiLp.norm_sq_eq_of_L2 _ p]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (norm_sq_componentLift_div hβ ℓ (p ℓ)).symm
  have hmem : ‖(Submodule.Quotient.mk g₀ : MixtureRKHS H β)‖ ^ 2 ∈ {r : ℝ |
      ∃ c : ∀ ℓ : Fin L, H ℓ,
        (∀ x, (Submodule.Quotient.mk g₀ : MixtureRKHS H β) x = ∑ ℓ, c ℓ x) ∧
          (∀ ℓ, β ℓ = 0 → c ℓ = 0) ∧ r = ∑ ℓ, ‖c ℓ‖ ^ 2 / β ℓ} :=
    ⟨c, hc_sum, hc_zero, hc_norm⟩
  refine le_antisymm (le_csInf ⟨‖(Submodule.Quotient.mk g₀ : MixtureRKHS H β)‖ ^ 2, hmem⟩ ?_)
    (csInf_le ⟨0, ?_⟩ hmem)
  · rintro _ ⟨c', hfc', hc0', rfl⟩
    exact rkhs_mixture_norm_le hβ _ c' hfc' hc0'
  · rintro _ ⟨c', _, _, rfl⟩
    exact Finset.sum_nonneg fun ℓ _ ↦ div_nonneg (sq_nonneg _) (hβ ℓ)

/-- **Infimal convolution RKHS norm identity for strictly positive weights**: when `β ℓ > 0` for
all `ℓ`, `‖f‖ ^ 2` equals the infimum of `∑ ℓ, ‖c ℓ‖ ^ 2 / β ℓ` over all decompositions
`f = ∑ ℓ, c ℓ` with `c ℓ ∈ H ℓ`. -/
theorem rkhs_mixture_norm_sq_of_pos {β : Fin L → ℝ} (hβ : ∀ ℓ, 0 < β ℓ) (f : MixtureRKHS H β) :
    ‖f‖ ^ 2 = sInf {r : ℝ |
      ∃ c : ∀ ℓ : Fin L, H ℓ,
        (∀ x, f x = ∑ ℓ, c ℓ x) ∧ r = ∑ ℓ, ‖c ℓ‖ ^ 2 / β ℓ} := by
  rw [rkhs_mixture_norm_sq (fun ℓ ↦ (hβ ℓ).le) f]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hfc, _, hr⟩
    exact ⟨c, hfc, hr⟩
  · rintro ⟨c, hfc, hr⟩
    exact ⟨c, hfc, fun ℓ h0 ↦ absurd h0 (ne_of_gt (hβ ℓ)), hr⟩

end MixtureRKHS

end KernelizedDiffusionMaps
