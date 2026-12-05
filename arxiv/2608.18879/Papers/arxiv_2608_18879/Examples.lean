module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jahangir Cheshmavar,
"Adaptive resolution frames: A multilevel framework in Hilbert spaces",
arXiv:2608.18879 (v1), https://arxiv.org/abs/2608.18879.
Original paper copyright (c) 2026 Jahangir Cheshmavar, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2608_18879/README.md.
-/

public import Papers.arxiv_2608_18879.Operators
public import Papers.arxiv_2608_18879.Perturbation

/-!
# Concrete Finite-Dimensional Examples and Example 2.7 Analysis

Formalization of the two finite-dimensional examples in `AR-Frames.tex` (`\label{exe.1}` and
Example 2.7), together with exact operator computations and the adjusted first-order Neumann
recovery for Example 2.7 (see `README.md#formalization-notes`, Note 3), inside
`namespace Papers.«arxiv-2608.18879»`. (The infinite-dimensional multilevel joint witness lives in
`Papers.«arxiv-2608.18879».JointWitness`.)

## Main declarations

- **Example 1.3 (coarse/fine denoising in `ℝ²`)**:
  `Papers.«arxiv-2608.18879».ex1Frame`, `Papers.«arxiv-2608.18879».ex1Weights`,
  `Papers.«arxiv-2608.18879».ex1Partition`, `Papers.«arxiv-2608.18879».isARFrameWithBounds_ex1`,
  `Papers.«arxiv-2608.18879».arFrameCLM_ex1_apply`,
  `Papers.«arxiv-2608.18879».arFrameEquiv_ex1_symm_apply`,
  `Papers.«arxiv-2608.18879».arDualFamily_ex1_zero`,
  `Papers.«arxiv-2608.18879».arDualFamily_ex1_one`,
  `Papers.«arxiv-2608.18879».arDualFamily_ex1_two`,
  `Papers.«arxiv-2608.18879».ex1OrigSignal`, `Papers.«arxiv-2608.18879».ex1NoisySignal`,
  `Papers.«arxiv-2608.18879».ex1CoarseDenoised`,
  `Papers.«arxiv-2608.18879».norm_ex1NoisySignal_sub_orig`,
  `Papers.«arxiv-2608.18879».norm_ex1CoarseDenoised_sub_orig`,
  `Papers.«arxiv-2608.18879».norm_ex1CoarseDenoised_sub_lt_noisy`.
- **Example 2.7 (Neumann perturbation and Note 3)**:
  `Papers.«arxiv-2608.18879».ex2PerturbedFrame`,
  `Papers.«arxiv-2608.18879».isWeightedBessel_ex2PerturbedFrame`,
  `Papers.«arxiv-2608.18879».norm_arAnalysisCLM_sub_ex2`,
  `Papers.«arxiv-2608.18879».isARFrameWithBounds_ex2PerturbedFrame`,
  `Papers.«arxiv-2608.18879».hasSum_arCanonicalReconstruct_neumann_ex2`,
  `Papers.«arxiv-2608.18879».ex2Signal`,
  `Papers.«arxiv-2608.18879».erratum3_ex2_discrepancies`,
  `Papers.«arxiv-2608.18879».erratum3_ex2_repaired_first_order_neumann_closer`.

## Source correspondence

Corresponds to Example 1.3 (`\label{exe.1}`, lines 304--372) and Example 2.7 (lines 885--965) of
`AR-Frames.tex` (`arXiv:2608.18879v1`). See `README.md#formalization-notes` (Note 3) regarding
the domain/codomain types of `R_f, R_g, T_1^*, E^*`, the weight `√λ_3 = √2` in `T_1^*`, and the
coordinate placement in `E^*(T_1 x)`, verified in `erratum3_ex2_discrepancies` and
`erratum3_ex2_repaired_first_order_neumann_closer`.
-/

public noncomputable section

namespace Papers.arxiv_2608_18879

open Function Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal lp

private lemma sqrt_two_ne_of_sq_ne {r : ℝ} (hr : r ^ 2 ≠ 2) : Real.sqrt 2 ≠ r :=
  fun h ↦ hr (by rw [← h, Real.sq_sqrt (by norm_num)])

/-! ### 1. Example 1.3: Two-Level `AR`-Frame and Coarse Denoising (`\label{exe.1}`) -/

section Example1Denoising

/-- Three-element `AR`-frame family in `EuclideanSpace ℝ (Fin 2)`. -/
def ex1Frame : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]

/-- Definitional equation for `ex1Frame`. -/
theorem ex1Frame_def (i : Fin 3) : ex1Frame i = match i with
    | 0 => WithLp.toLp 2 ![1, 0]
    | 1 => WithLp.toLp 2 ![0, 1]
    | 2 => WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] := by
  rfl

@[simp, grind =] theorem ex1Frame_zero : ex1Frame 0 = WithLp.toLp 2 ![1, 0] := by rfl
@[simp, grind =] theorem ex1Frame_one : ex1Frame 1 = WithLp.toLp 2 ![0, 1] := by rfl
@[simp, grind =] theorem ex1Frame_two :
    ex1Frame 2 = WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] := by
  rfl

/-- Resolution weights `![1, 1, 2]` on `Fin 3`. -/
def ex1Weights : Fin 3 → ℝ := ![1, 1, 2]

/-- Definitional equation for `ex1Weights`. -/
theorem ex1Weights_def : ex1Weights = ![1, 1, 2] := by rfl

@[simp, grind =] theorem ex1Weights_zero : ex1Weights 0 = 1 := by rfl
@[simp, grind =] theorem ex1Weights_one : ex1Weights 1 = 1 := by rfl
@[simp, grind =] theorem ex1Weights_two : ex1Weights 2 = 2 := by rfl

/-- Two-level partition of `Fin 3` into coarse level `{0, 1}` and fine level `{2}`. -/
def ex1Partition : ℕ → Set (Fin 3)
  | 0 => {0, 1}
  | 1 => {2}
  | _ + 2 => ∅

/-- Definitional equation for `ex1Partition`. -/
theorem ex1Partition_def (k : ℕ) :
    ex1Partition k = match k with | 0 => {0, 1} | 1 => {2} | _ + 2 => ∅ := by
  rfl

@[simp, grind =] theorem ex1Partition_zero : ex1Partition 0 = {0, 1} := by rfl
@[simp, grind =] theorem ex1Partition_one : ex1Partition 1 = {2} := by rfl
@[simp, grind =] theorem ex1Partition_add_two (k : ℕ) : ex1Partition (k + 2) = ∅ := by rfl

private lemma isIndexPartition_ex1Partition : IsIndexPartition ex1Partition := by
  rw [isIndexPartition_iff]
  refine ⟨fun j k hjk ↦ ?_, Set.eq_univ_iff_forall.mpr fun i ↦ ?_⟩
  · dsimp only [Function.onFun]
    match j, k with
    | 0, 0 => exact (hjk rfl).elim
    | 1, 1 => exact (hjk rfl).elim
    | 0, 1 => rw [Set.disjoint_iff_inter_eq_empty]; ext x; fin_cases x <;> simp
    | 1, 0 => rw [Set.disjoint_iff_inter_eq_empty]; ext x; fin_cases x <;> simp
    | _, _ + 2 => simp
    | _ + 2, 0 => simp
    | _ + 2, 1 => simp
  · fin_cases i
    · exact Set.mem_iUnion.mpr ⟨0, by simp⟩
    · exact Set.mem_iUnion.mpr ⟨0, by simp⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simp⟩

private lemma inner_ex1Frame_zero (x : EuclideanSpace ℝ (Fin 2)) : ⟪ex1Frame 0, x⟫_ℝ = x 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_ex1Frame_one (x : EuclideanSpace ℝ (Fin 2)) : ⟪ex1Frame 1, x⟫_ℝ = x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_ex1Frame_two (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪ex1Frame 2, x⟫_ℝ = (x 0 + x 1) / Real.sqrt 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- `(ex1Frame, ex1Weights, ex1Partition)` is an `AR`-frame on `EuclideanSpace ℝ (Fin 2)` with
sharp bounds `A = 1` and `B = 3`. -/
theorem isARFrameWithBounds_ex1 : IsARFrameWithBounds ℝ ex1Frame ex1Weights ex1Partition 1 3 := by
  have hw : ∀ i, 0 < ex1Weights i := fun i ↦ by fin_cases i <;> simp
  refine isARFrameWithBounds_iff.mpr
    ⟨hw, isIndexPartition_ex1Partition, by norm_num, by norm_num, fun x ↦ ?_⟩
  have hsum : Summable (fun i : Fin 3 ↦ ex1Weights i * ‖⟪ex1Frame i, x⟫_ℝ‖ ^ 2) :=
    Summable.of_finite
  have hiter := (isIndexPartition_ex1Partition.summable_iff_iterated
    (fun i ↦ mul_nonneg (hw i).le (sq_nonneg _))).mp hsum
  have htot : (∑' i : Fin 3, ex1Weights i * ‖⟪ex1Frame i, x⟫_ℝ‖ ^ 2) =
      2 * x 0 ^ 2 + 2 * x 0 * x 1 + 2 * x 1 ^ 2 := by
    rw [tsum_fintype, Fin.sum_univ_three, ex1Weights_zero, ex1Weights_one, ex1Weights_two,
      inner_ex1Frame_zero, inner_ex1Frame_one, inner_ex1Frame_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [isIndexPartition_ex1Partition.tsum_eq_iterated hsum, htot, hnorm]
  exact ⟨hiter.1, hiter.2, by nlinarith [sq_nonneg (x 0 + x 1)],
    by nlinarith [sq_nonneg (x 0 - x 1)]⟩

/-- Explicit action `S x = (2 x₀ + x₁, x₀ + 2 x₁)` of the `AR`-frame operator. -/
theorem arFrameCLM_ex1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    arFrameCLM isARFrameWithBounds_ex1.isWeightedBessel x =
      WithLp.toLp 2 ![2 * x 0 + x 1, x 0 + 2 * x 1] := by
  have h := (hasSum_arFrameCLM isARFrameWithBounds_ex1.isWeightedBessel x).unique
    (hasSum_fintype _)
  rw [h, Fin.sum_univ_three, inner_ex1Frame_zero, inner_ex1Frame_one, inner_ex1Frame_two]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  ext j
  fin_cases j <;>
    (simp [ex1Weights_zero, ex1Weights_one, ex1Weights_two, ex1Frame_zero, ex1Frame_one,
      ex1Frame_two]; field_simp [hs2_ne]; rw [hs2]; ring)

/-- Explicit inverse `S⁻¹ x = ((2 x₀ - x₁) / 3, (-x₀ + 2 x₁) / 3)` of the `AR`-frame operator. -/
theorem arFrameEquiv_ex1_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (arFrameEquiv isARFrameWithBounds_ex1).symm x =
      WithLp.toLp 2 ![(2 * x 0 - x 1) / 3, (-x 0 + 2 * x 1) / 3] := by
  refine (arFrameEquiv isARFrameWithBounds_ex1).symm_apply_eq.mpr ?_
  rw [arFrameEquiv_apply, arFrameCLM_ex1_apply]
  ext j
  fin_cases j <;> · simp; ring

/-- First canonical dual vector `f̃₀ = (2 / 3, -1 / 3)`. -/
theorem arDualFamily_ex1_zero :
    arDualFamily isARFrameWithBounds_ex1 0 = WithLp.toLp 2 ![2 / 3, -1 / 3] := by
  rw [arDualFamily_def, arFrameEquiv_ex1_symm_apply]
  ext j
  fin_cases j <;> simp

/-- Second canonical dual vector `f̃₁ = (-1 / 3, 2 / 3)`. -/
theorem arDualFamily_ex1_one :
    arDualFamily isARFrameWithBounds_ex1 1 = WithLp.toLp 2 ![-1 / 3, 2 / 3] := by
  rw [arDualFamily_def, arFrameEquiv_ex1_symm_apply]
  ext j
  fin_cases j <;> simp

/-- Third canonical dual vector `f̃₂ = (2 / (3 √2), 2 / (3 √2))`. -/
theorem arDualFamily_ex1_two : arDualFamily isARFrameWithBounds_ex1 2 =
    WithLp.toLp 2 ![2 / (3 * Real.sqrt 2), 2 / (3 * Real.sqrt 2)] := by
  rw [arDualFamily_def, arFrameEquiv_ex1_symm_apply]
  ext j
  fin_cases j <;> · simp; ring

/-- Original clean signal `x_orig = (3, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def ex1OrigSignal : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 1]

/-- Definitional equation for `ex1OrigSignal`. -/
theorem ex1OrigSignal_def : ex1OrigSignal = WithLp.toLp 2 ![3, 1] := by rfl

@[simp, grind =] theorem ex1OrigSignal_zero : ex1OrigSignal 0 = 3 := by rfl
@[simp, grind =] theorem ex1OrigSignal_one : ex1OrigSignal 1 = 1 := by rfl

/-- Observed noisy signal `x_noisy := x_orig + 5 • f₂` corrupted along the fine-level vector
`f₂`. -/
def ex1NoisySignal : EuclideanSpace ℝ (Fin 2) := ex1OrigSignal + (5 : ℝ) • ex1Frame 2

/-- Definitional equation for `ex1NoisySignal`. -/
theorem ex1NoisySignal_def : ex1NoisySignal = ex1OrigSignal + (5 : ℝ) • ex1Frame 2 := by rfl

@[simp, grind =] theorem ex1NoisySignal_apply (j : Fin 2) :
    ex1NoisySignal j = ex1OrigSignal j + 5 * ex1Frame 2 j := by
  rfl

/-- Coarse-level denoised signal `x^{(1)} := ⟪f₀, x_noisy⟫ f̃₀ + ⟪f₁, x_noisy⟫ f̃₁`. -/
def ex1CoarseDenoised : EuclideanSpace ℝ (Fin 2) :=
  ⟪ex1Frame 0, ex1NoisySignal⟫_ℝ • arDualFamily isARFrameWithBounds_ex1 0 +
    ⟪ex1Frame 1, ex1NoisySignal⟫_ℝ • arDualFamily isARFrameWithBounds_ex1 1

/-- Definitional equation for `ex1CoarseDenoised`. -/
theorem ex1CoarseDenoised_def : ex1CoarseDenoised =
    ⟪ex1Frame 0, ex1NoisySignal⟫_ℝ • arDualFamily isARFrameWithBounds_ex1 0 +
      ⟪ex1Frame 1, ex1NoisySignal⟫_ℝ • arDualFamily isARFrameWithBounds_ex1 1 := by
  rfl

@[simp, grind =] theorem ex1CoarseDenoised_apply (j : Fin 2) : ex1CoarseDenoised j =
    ⟪ex1Frame 0, ex1NoisySignal⟫_ℝ * arDualFamily isARFrameWithBounds_ex1 0 j +
      ⟪ex1Frame 1, ex1NoisySignal⟫_ℝ * arDualFamily isARFrameWithBounds_ex1 1 j := by
  rfl

/-- Exact Euclidean error `‖ex1NoisySignal - ex1OrigSignal‖ = 5` before denoising. -/
theorem norm_ex1NoisySignal_sub_orig : ‖ex1NoisySignal - ex1OrigSignal‖ = 5 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [ex1NoisySignal_def, add_sub_cancel_left, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.smul_apply, ex1Frame_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Exact Euclidean error `‖ex1CoarseDenoised - ex1OrigSignal‖ = (4 √2 - 5) / 3` after coarse
denoising. -/
theorem norm_ex1CoarseDenoised_sub_orig :
    ‖ex1CoarseDenoised - ex1OrigSignal‖ = (4 * Real.sqrt 2 - 5) / 3 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hgt : 0 ≤ (4 * Real.sqrt 2 - 5) / 3 := by
    have h4 : (5 : ℝ) ≤ 4 * Real.sqrt 2 := le_of_sq_le_sq (by nlinarith [hs2]) (by positivity)
    linarith
  refine (sq_eq_sq₀ (norm_nonneg _) hgt).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, ex1CoarseDenoised_apply, inner_ex1Frame_zero, inner_ex1Frame_one,
    ex1NoisySignal_apply, ex1OrigSignal_zero, ex1OrigSignal_one, ex1Frame_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, arDualFamily_ex1_zero,
    arDualFamily_ex1_one, Real.norm_eq_abs, sq_abs]
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hs2_ne]
  nlinarith [hs2]

/-- Coarse-level `AR`-frame truncation strictly reduces the Euclidean reconstruction error:
`‖ex1CoarseDenoised - ex1OrigSignal‖ < ‖ex1NoisySignal - ex1OrigSignal‖`. -/
theorem norm_ex1CoarseDenoised_sub_lt_noisy :
    ‖ex1CoarseDenoised - ex1OrigSignal‖ < ‖ex1NoisySignal - ex1OrigSignal‖ := by
  rw [norm_ex1CoarseDenoised_sub_orig, norm_ex1NoisySignal_sub_orig]
  have hs2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  linarith

end Example1Denoising

/-! ### 2. Example 2.7: Perturbation, Neumann Series, and Exact Recovery -/

section Example2Perturbation

/-- Perturbed frame family `g₀ = (1, 1/10)`, `g₁ = (0, 1)`, `g₂ = (1/√2, 1/√2)` in `ℝ²`. -/
def ex2PerturbedFrame : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 1 / 10]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]

/-- Definitional equation for `ex2PerturbedFrame`. -/
theorem ex2PerturbedFrame_def (i : Fin 3) : ex2PerturbedFrame i = match i with
    | 0 => WithLp.toLp 2 ![1, 1 / 10]
    | 1 => WithLp.toLp 2 ![0, 1]
    | 2 => WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] := by
  rfl

@[simp, grind =] theorem ex2PerturbedFrame_zero :
    ex2PerturbedFrame 0 = WithLp.toLp 2 ![1, 1 / 10] := by
  rfl

@[simp, grind =] theorem ex2PerturbedFrame_one :
    ex2PerturbedFrame 1 = WithLp.toLp 2 ![0, 1] := by
  rfl

@[simp, grind =] theorem ex2PerturbedFrame_two :
    ex2PerturbedFrame 2 = WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] := by
  rfl

private lemma inner_ex2PerturbedFrame_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪ex2PerturbedFrame 0, x⟫_ℝ = x 0 + (1 / 10 : ℝ) * x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma inner_ex2PerturbedFrame_one (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪ex2PerturbedFrame 1, x⟫_ℝ = x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]

private lemma inner_ex2PerturbedFrame_two (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪ex2PerturbedFrame 2, x⟫_ℝ = (x 0 + x 1) / Real.sqrt 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- `(ex2PerturbedFrame, ex1Weights)` is a weighted Bessel family on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isWeightedBessel_ex2PerturbedFrame :
    IsWeightedBessel ℝ ex2PerturbedFrame ex1Weights := by
  have hw : ∀ i, 0 < ex1Weights i := fun i ↦ by fin_cases i <;> simp
  refine isWeightedBessel_iff.mpr ⟨4, isWeightedBesselWithBound_iff.mpr
    ⟨hw, by norm_num, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩⟩
  have htot : (∑' i : Fin 3, ex1Weights i * ‖⟪ex2PerturbedFrame i, x⟫_ℝ‖ ^ 2) =
      2 * x 0 ^ 2 + (11 / 5) * x 0 * x 1 + (201 / 100) * x 1 ^ 2 := by
    rw [tsum_fintype, Fin.sum_univ_three, ex1Weights_zero, ex1Weights_one, ex1Weights_two,
      inner_ex2PerturbedFrame_zero, inner_ex2PerturbedFrame_one, inner_ex2PerturbedFrame_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [htot, hnorm]
  nlinarith [sq_nonneg (x 0 - (11 / 10) * x 1)]

/-- Pointwise form of the analysis perturbation `(T₁ - T₂) x = lp.single 2 0 (-(1/10) * x 1)`. -/
theorem arAnalysisCLM_sub_ex2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (arAnalysisCLM isARFrameWithBounds_ex1.isWeightedBessel -
        arAnalysisCLM isWeightedBessel_ex2PerturbedFrame) x =
      lp.single 2 (0 : Fin 3) (-(1 / 10) * x 1) := by
  ext i
  rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, arAnalysisCLM_apply, arAnalysisCLM_apply]
  rcases i with ⟨_ | _ | _ | _, hi⟩
  · change (Real.sqrt (ex1Weights 0) : ℝ) * ⟪ex1Frame 0, x⟫_ℝ -
        (Real.sqrt (ex1Weights 0) : ℝ) * ⟪ex2PerturbedFrame 0, x⟫_ℝ =
      (lp.single (E := fun _ : Fin 3 ↦ ℝ) 2 (0 : Fin 3) (-(1 / 10) * x 1)) 0
    rw [lp.single_apply_self, ex1Weights_zero, Real.sqrt_one, one_mul, one_mul,
      inner_ex1Frame_zero, inner_ex2PerturbedFrame_zero]
    ring
  · change (Real.sqrt (ex1Weights 1) : ℝ) * ⟪ex1Frame 1, x⟫_ℝ -
        (Real.sqrt (ex1Weights 1) : ℝ) * ⟪ex2PerturbedFrame 1, x⟫_ℝ =
      (lp.single (E := fun _ : Fin 3 ↦ ℝ) 2 (0 : Fin 3) (-(1 / 10) * x 1)) 1
    rw [lp.single_apply_ne (E := fun _ : Fin 3 ↦ ℝ) 2 (0 : Fin 3) (-(1 / 10) * x 1) (by decide),
      inner_ex1Frame_one, inner_ex2PerturbedFrame_one, sub_self]
  · change (Real.sqrt (ex1Weights 2) : ℝ) * ⟪ex1Frame 2, x⟫_ℝ -
        (Real.sqrt (ex1Weights 2) : ℝ) * ⟪ex2PerturbedFrame 2, x⟫_ℝ =
      (lp.single (E := fun _ : Fin 3 ↦ ℝ) 2 (0 : Fin 3) (-(1 / 10) * x 1)) 2
    rw [lp.single_apply_ne (E := fun _ : Fin 3 ↦ ℝ) 2 (0 : Fin 3) (-(1 / 10) * x 1) (by decide),
      inner_ex1Frame_two, inner_ex2PerturbedFrame_two, sub_self]
  · omega

/-- Exact operator norm `‖T₁ - T₂‖ = 1 / 10` for the perturbation from `ex1Frame` to
`ex2PerturbedFrame`. -/
theorem norm_arAnalysisCLM_sub_ex2 :
    ‖arAnalysisCLM isARFrameWithBounds_ex1.isWeightedBessel -
      arAnalysisCLM isWeightedBessel_ex2PerturbedFrame‖ = 1 / 10 := by
  let E := arAnalysisCLM isARFrameWithBounds_ex1.isWeightedBessel -
    arAnalysisCLM isWeightedBessel_ex2PerturbedFrame
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    change ‖E x‖ ≤ (1 / 10 : ℝ) * ‖x‖
    rw [arAnalysisCLM_sub_ex2_apply, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
      Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    have hx1 : |x 1| ≤ ‖x‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg x)
      rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs, sq_nonneg]
    exact mul_le_mul_of_nonneg_left hx1 (by norm_num)
  · let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₁_norm : ‖e₁‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e₁]
    have hE_e₁ : ‖E e₁‖ = 1 / 10 := by
      rw [show E = arAnalysisCLM isARFrameWithBounds_ex1.isWeightedBessel -
          arAnalysisCLM isWeightedBessel_ex2PerturbedFrame from rfl,
        arAnalysisCLM_sub_ex2_apply, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
        Real.norm_eq_abs]
      simp [e₁, abs_of_pos]
    calc (1 / 10 : ℝ) = ‖E e₁‖ := hE_e₁.symm
      _ ≤ ‖E‖ * ‖e₁‖ := E.le_opNorm e₁
      _ = ‖E‖ := by rw [he₁_norm, mul_one]

/-- The perturbed family `(ex2PerturbedFrame, ex1Weights, ex1Partition)` is an `AR`-frame on
`EuclideanSpace ℝ (Fin 2)` with bounds `(1 - 1 / 10) ^ 2` and `(√3 + 1 / 10) ^ 2`. -/
theorem isARFrameWithBounds_ex2PerturbedFrame :
    IsARFrameWithBounds ℝ ex2PerturbedFrame ex1Weights ex1Partition
      ((1 - 1 / 10) ^ 2) ((Real.sqrt 3 + 1 / 10) ^ 2) := by
  have hE : ‖arAnalysisCLM isARFrameWithBounds_ex1.isWeightedBessel -
      arAnalysisCLM isWeightedBessel_ex2PerturbedFrame‖ < Real.sqrt 1 := by
    rw [norm_arAnalysisCLM_sub_ex2, Real.sqrt_one]
    norm_num
  simpa only [Real.sqrt_one, norm_arAnalysisCLM_sub_ex2] using
    isARFrameWithBounds_of_norm_arAnalysisCLM_sub_lt isARFrameWithBounds_ex1
      isWeightedBessel_ex2PerturbedFrame hE

/-- Smallness condition `‖T₁ - T₂‖ < √(3 + 1) - √3` for Neumann-series reconstruction of
`ex2PerturbedFrame`. -/
theorem norm_arAnalysisCLM_sub_ex2_lt_sqrt_add_sub :
    ‖arAnalysisCLM isARFrameWithBounds_ex1.isWeightedBessel -
      arAnalysisCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel‖ <
      Real.sqrt (3 + 1) - Real.sqrt 3 := by
  rw [show arAnalysisCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel =
      arAnalysisCLM isWeightedBessel_ex2PerturbedFrame from rfl, norm_arAnalysisCLM_sub_ex2]
  have hs3 : Real.sqrt 3 < 19 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  rw [show (3 + 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Convergent Neumann-series representation of `arCanonicalReconstruct` for
`ex2PerturbedFrame`. -/
theorem hasSum_arCanonicalReconstruct_neumann_ex2 :
    let E := arAnalysisCLM isARFrameWithBounds_ex1.isWeightedBessel -
      arAnalysisCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel
    let Sinv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (arFrameEquiv isARFrameWithBounds_ex1).symm
    let ΔS := arFrameCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel -
      arFrameCLM isARFrameWithBounds_ex1.isWeightedBessel
    HasSum (fun n : ℕ ↦
        ((-(Sinv ∘L ΔS)) ^ n) ∘L
          (arCanonicalReconstruct isARFrameWithBounds_ex1 - Sinv ∘L E.adjoint))
      (arCanonicalReconstruct isARFrameWithBounds_ex2PerturbedFrame) :=
  hasSum_arCanonicalReconstruct_neumann_of_isARFrame isARFrameWithBounds_ex1
    isARFrameWithBounds_ex2PerturbedFrame norm_arAnalysisCLM_sub_ex2_lt_sqrt_add_sub

/-- Closed form of the weighted synthesis operator `T₁^* : ℓ²(Fin 3, ℝ) →L[ℝ] ℝ²`. -/
theorem arSynthesisCLM_ex1_apply (c : lp (fun _ : Fin 3 ↦ ℝ) 2) :
    arSynthesisCLM isARFrameWithBounds_ex1.isWeightedBessel c =
      WithLp.toLp 2 ![c 0 + c 2, c 1 + c 2] := by
  have h := (hasSum_arSynthesisCLM isARFrameWithBounds_ex1.isWeightedBessel c).unique
    (hasSum_fintype _)
  rw [h, Fin.sum_univ_three]
  ext j
  fin_cases j <;>
    simp [ex1Weights_zero, ex1Weights_one, ex1Weights_two, ex1Frame_zero, ex1Frame_one,
      ex1Frame_two]

/-- Closed form of `R_f = S_f⁻¹ ∘L T₁^* : ℓ²(Fin 3, ℝ) →L[ℝ] ℝ²`. -/
theorem arCanonicalReconstruct_ex1_apply (c : lp (fun _ : Fin 3 ↦ ℝ) 2) :
    arCanonicalReconstruct isARFrameWithBounds_ex1 c =
      WithLp.toLp 2 ![(2 * c 0 - c 1 + c 2) / 3, (-c 0 + 2 * c 1 + c 2) / 3] := by
  rw [arCanonicalReconstruct_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    adjoint_arAnalysisCLM, arSynthesisCLM_ex1_apply, arFrameEquiv_ex1_symm_apply]
  ext j
  fin_cases j <;> · simp; ring

/-- Closed form of `E^* : ℓ²(Fin 3, ℝ) →L[ℝ] ℝ²` (`E^* c = (0, -c₀ / 10)`). -/
theorem adjoint_arAnalysisCLM_sub_ex2_apply (c : lp (fun _ : Fin 3 ↦ ℝ) 2) :
    (arAnalysisCLM isARFrameWithBounds_ex1.isWeightedBessel -
        arAnalysisCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel).adjoint c =
      WithLp.toLp 2 ![0, -(1 / 10) * c 0] := by
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, arAnalysisCLM_sub_ex2_apply, lp.inner_single_left,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Closed form of `S_g x = (2 x₀ + (11/10) x₁, (11/10) x₀ + (201/100) x₁)`. -/
theorem arFrameCLM_ex2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    arFrameCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel x =
      WithLp.toLp 2 ![2 * x 0 + (11 / 10) * x 1, (11 / 10) * x 0 + (201 / 100) * x 1] := by
  have h := (hasSum_arFrameCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel x).unique
    (hasSum_fintype _)
  rw [h, Fin.sum_univ_three, inner_ex2PerturbedFrame_zero, inner_ex2PerturbedFrame_one,
    inner_ex2PerturbedFrame_two]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  ext j
  fin_cases j <;>
    (simp [ex1Weights_zero, ex1Weights_one, ex1Weights_two, ex2PerturbedFrame_zero,
      ex2PerturbedFrame_one, ex2PerturbedFrame_two]; field_simp [hs2_ne]; rw [hs2]; ring)

/-- Closed form of `S_g⁻¹ y`. -/
theorem arFrameEquiv_ex2_symm_apply (y : EuclideanSpace ℝ (Fin 2)) :
    (arFrameEquiv isARFrameWithBounds_ex2PerturbedFrame).symm y =
      WithLp.toLp 2 ![(201 * y 0 - 110 * y 1) / 281, (-110 * y 0 + 200 * y 1) / 281] := by
  refine (arFrameEquiv isARFrameWithBounds_ex2PerturbedFrame).symm_apply_eq.mpr ?_
  rw [arFrameEquiv_apply, arFrameCLM_ex2_apply]
  ext j
  fin_cases j <;> · simp; ring

/-- Closed form of `T₂^* : ℓ²(Fin 3, ℝ) →L[ℝ] ℝ²`. -/
theorem arSynthesisCLM_ex2_apply (c : lp (fun _ : Fin 3 ↦ ℝ) 2) :
    arSynthesisCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel c =
      WithLp.toLp 2 ![c 0 + c 2, (1 / 10) * c 0 + c 1 + c 2] := by
  have h := (hasSum_arSynthesisCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel c).unique
    (hasSum_fintype _)
  rw [h, Fin.sum_univ_three]
  ext j
  fin_cases j
  · simp [ex1Weights_zero, ex1Weights_one, ex1Weights_two, ex2PerturbedFrame_zero,
      ex2PerturbedFrame_one, ex2PerturbedFrame_two]
  · simp [ex1Weights_zero, ex1Weights_one, ex1Weights_two, ex2PerturbedFrame_zero,
      ex2PerturbedFrame_one, ex2PerturbedFrame_two]
    ring

/-- Test signal `x = (1, 2)` in `EuclideanSpace ℝ (Fin 2)`. -/
def ex2Signal : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]

/-- Definitional equation for `ex2Signal`. -/
theorem ex2Signal_def : ex2Signal = WithLp.toLp 2 ![1, 2] := by rfl

@[simp, grind =] theorem ex2Signal_zero : ex2Signal 0 = 1 := by rfl
@[simp, grind =] theorem ex2Signal_one : ex2Signal 1 = 2 := by rfl

private lemma ex2_T1_ex2Signal_coords :
    let c₁ := arAnalysisCLM isARFrameWithBounds_ex1.isWeightedBessel ex2Signal
    c₁ 0 = 1 ∧ c₁ 1 = 2 ∧ c₁ 2 = 3 := by
  intro c₁
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [show c₁ 0 = (arAnalysisCLM isARFrameWithBounds_ex1.isWeightedBessel ex2Signal :
        Fin 3 → ℝ) 0 from rfl, arAnalysisCLM_apply, ex1Weights_zero, Real.sqrt_one,
      inner_ex1Frame_zero, ex2Signal_zero]
    norm_num
  · rw [show c₁ 1 = (arAnalysisCLM isARFrameWithBounds_ex1.isWeightedBessel ex2Signal :
        Fin 3 → ℝ) 1 from rfl, arAnalysisCLM_apply, ex1Weights_one, Real.sqrt_one,
      inner_ex1Frame_one, ex2Signal_one]
    norm_num
  · rw [show c₁ 2 = (arAnalysisCLM isARFrameWithBounds_ex1.isWeightedBessel ex2Signal :
        Fin 3 → ℝ) 2 from rfl, arAnalysisCLM_apply, ex1Weights_two, inner_ex1Frame_two,
      ex2Signal_zero, ex2Signal_one]
    field_simp [hs2]
    norm_num

private lemma ex2_T2_ex2Signal_coords :
    let c₂ := arAnalysisCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel ex2Signal
    c₂ 0 = 6 / 5 ∧ c₂ 1 = 2 ∧ c₂ 2 = 3 := by
  intro c₂
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [show c₂ 0 = (arAnalysisCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel
        ex2Signal : Fin 3 → ℝ) 0 from rfl, arAnalysisCLM_apply, ex1Weights_zero, Real.sqrt_one,
      inner_ex2PerturbedFrame_zero, ex2Signal_zero, ex2Signal_one]
    norm_num
  · rw [show c₂ 1 = (arAnalysisCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel
        ex2Signal : Fin 3 → ℝ) 1 from rfl, arAnalysisCLM_apply, ex1Weights_one, Real.sqrt_one,
      inner_ex2PerturbedFrame_one, ex2Signal_one]
    norm_num
  · rw [show c₂ 2 = (arAnalysisCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel
        ex2Signal : Fin 3 → ℝ) 2 from rfl, arAnalysisCLM_apply, ex1Weights_two,
      inner_ex2PerturbedFrame_two, ex2Signal_zero, ex2Signal_one]
    field_simp [hs2]
    norm_num

/-- Exact arithmetic comparison at `ex2Signal = (1, 2)`: verifies `T₁^* (T₁ x) = (4, 5)` against
the unweighted vector `(1 + 3/√2, 2 + 3/√2)`, verifies `S_f⁻¹ (E^* (T₁ x)) = (1/30, -1/15)`
against `(-2/15, 1/15)`, and evaluates exact first-order Neumann vectors on `T₁ x` and `T₂ x`. -/
theorem erratum3_ex2_discrepancies :
    let E := arAnalysisCLM isARFrameWithBounds_ex1.isWeightedBessel -
      arAnalysisCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel
    let Sinv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (arFrameEquiv isARFrameWithBounds_ex1).symm
    let c₁ := arAnalysisCLM isARFrameWithBounds_ex1.isWeightedBessel ex2Signal
    let c₂ := arAnalysisCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel ex2Signal
    arSynthesisCLM isARFrameWithBounds_ex1.isWeightedBessel c₁ = WithLp.toLp 2 ![4, 5] ∧
      arSynthesisCLM isARFrameWithBounds_ex1.isWeightedBessel c₁ ≠
        WithLp.toLp 2 ![1 + 3 / Real.sqrt 2, 2 + 3 / Real.sqrt 2] ∧
      arCanonicalReconstruct isARFrameWithBounds_ex1 c₁ = ex2Signal ∧
      Sinv (WithLp.toLp 2 ![1 + 3 / Real.sqrt 2, 2 + 3 / Real.sqrt 2]) ≠ ex2Signal ∧
      Sinv (E.adjoint c₁) = WithLp.toLp 2 ![1 / 30, -1 / 15] ∧
      Sinv (WithLp.toLp 2 ![-(1 / 5), 0]) = WithLp.toLp 2 ![-(2 / 15), 1 / 15] ∧
      (arCanonicalReconstruct isARFrameWithBounds_ex1 - Sinv ∘L E.adjoint) c₁ =
        WithLp.toLp 2 ![29 / 30, 31 / 15] ∧
      arCanonicalReconstruct isARFrameWithBounds_ex2PerturbedFrame c₁ =
        WithLp.toLp 2 ![243 / 281, 580 / 281] ∧
      (arCanonicalReconstruct isARFrameWithBounds_ex1 - Sinv ∘L E.adjoint) c₂ =
        WithLp.toLp 2 ![82 / 75, 151 / 75] ∧
      (arCanonicalReconstruct isARFrameWithBounds_ex1 - Sinv ∘L E.adjoint) c₂ ≠
        WithLp.toLp 2 ![1 / Real.sqrt 2 + 2 / 15, 1 + 1 / Real.sqrt 2 - 1 / 15] := by
  intro E Sinv c₁ c₂
  obtain ⟨hc₁0, hc₁1, hc₁2⟩ := ex2_T1_ex2Signal_coords
  obtain ⟨hc₂0, hc₂1, hc₂2⟩ := ex2_T2_ex2Signal_coords
  have hT1s : arSynthesisCLM isARFrameWithBounds_ex1.isWeightedBessel c₁ =
      WithLp.toLp 2 ![4, 5] := by
    rw [arSynthesisCLM_ex1_apply, hc₁0, hc₁1, hc₁2]
    ext j
    fin_cases j <;> norm_num
  have hRf1 : arCanonicalReconstruct isARFrameWithBounds_ex1 c₁ = ex2Signal :=
    arCanonicalReconstruct_apply_arAnalysisCLM isARFrameWithBounds_ex1 ex2Signal
  have hSinvE1 : Sinv (E.adjoint c₁) = WithLp.toLp 2 ![1 / 30, -1 / 15] := by
    dsimp only [Sinv, E]
    rw [adjoint_arAnalysisCLM_sub_ex2_apply, hc₁0, ContinuousLinearEquiv.coe_coe,
      arFrameEquiv_ex1_symm_apply]
    ext j
    fin_cases j <;> norm_num
  have hSinvPaper :
      Sinv (WithLp.toLp 2 ![-(1 / 5), 0]) = WithLp.toLp 2 ![-(2 / 15), 1 / 15] := by
    dsimp only [Sinv]
    rw [ContinuousLinearEquiv.coe_coe, arFrameEquiv_ex1_symm_apply]
    ext j
    fin_cases j <;> norm_num
  have hN1 : (arCanonicalReconstruct isARFrameWithBounds_ex1 - Sinv ∘L E.adjoint) c₁ =
      WithLp.toLp 2 ![29 / 30, 31 / 15] := by
    rw [sub_apply, ContinuousLinearMap.comp_apply, hRf1, hSinvE1]
    ext j
    fin_cases j <;> norm_num
  have hRg1 : arCanonicalReconstruct isARFrameWithBounds_ex2PerturbedFrame c₁ =
      WithLp.toLp 2 ![243 / 281, 580 / 281] := by
    rw [arCanonicalReconstruct_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      adjoint_arAnalysisCLM, arSynthesisCLM_ex2_apply, hc₁0, hc₁1, hc₁2,
      arFrameEquiv_ex2_symm_apply]
    ext j
    fin_cases j <;> norm_num
  have hN2 : (arCanonicalReconstruct isARFrameWithBounds_ex1 - Sinv ∘L E.adjoint) c₂ =
      WithLp.toLp 2 ![82 / 75, 151 / 75] := by
    dsimp only [Sinv, E]
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      arCanonicalReconstruct_ex1_apply, adjoint_arAnalysisCLM_sub_ex2_apply,
      arFrameEquiv_ex1_symm_apply, hc₂0, hc₂1, hc₂2]
    ext j
    fin_cases j <;> norm_num
  refine ⟨hT1s, ?_, hRf1, ?_, hSinvE1, hSinvPaper, hN1, hRg1, hN2, ?_⟩
  · intro h
    rw [hT1s] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [Matrix.cons_val_zero] at h0
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : Real.sqrt 2 = 1 := by
      have hdiv : 3 / Real.sqrt 2 = 3 := by linarith
      field_simp [hs2_ne] at hdiv
      linarith
    exact sqrt_two_ne_of_sq_ne (by norm_num) hs2
  · intro h
    dsimp only [Sinv] at h
    rw [ContinuousLinearEquiv.coe_coe, arFrameEquiv_ex1_symm_apply] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ex2Signal_zero] at h0
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : Real.sqrt 2 = 1 := by
      field_simp [hs2_ne] at h0
      linarith
    exact sqrt_two_ne_of_sq_ne (by norm_num) hs2
  · intro h
    rw [hN2] at h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp only [Matrix.cons_val_zero] at h0
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : Real.sqrt 2 = 25 / 24 := by
      field_simp [hs2_ne] at h0
      linarith
    exact sqrt_two_ne_of_sq_ne (by norm_num) hs2

/-- On perturbed analysis coefficients `c₂ = T₂ x`, the first-order Neumann approximation
`(R_f - S_f⁻¹ E^*) c₂ = (82/75, 151/75)` has Euclidean error `√2 / 15 < √5 / 15 = ‖R_f c₂ - x‖`,
strictly improving recovery of `x = (1, 2)`. -/
theorem erratum3_ex2_repaired_first_order_neumann_closer :
    let E := arAnalysisCLM isARFrameWithBounds_ex1.isWeightedBessel -
      arAnalysisCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel
    let Sinv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (arFrameEquiv isARFrameWithBounds_ex1).symm
    let c₂ := arAnalysisCLM isARFrameWithBounds_ex2PerturbedFrame.isWeightedBessel ex2Signal
    ‖(arCanonicalReconstruct isARFrameWithBounds_ex1 - Sinv ∘L E.adjoint) c₂ - ex2Signal‖ =
        Real.sqrt 2 / 15 ∧
      ‖arCanonicalReconstruct isARFrameWithBounds_ex1 c₂ - ex2Signal‖ = Real.sqrt 5 / 15 ∧
      ‖(arCanonicalReconstruct isARFrameWithBounds_ex1 - Sinv ∘L E.adjoint) c₂ - ex2Signal‖ <
        ‖arCanonicalReconstruct isARFrameWithBounds_ex1 c₂ - ex2Signal‖ := by
  intro E Sinv c₂
  obtain ⟨hc₂0, hc₂1, hc₂2⟩ := ex2_T2_ex2Signal_coords
  have hN2 : (arCanonicalReconstruct isARFrameWithBounds_ex1 - Sinv ∘L E.adjoint) c₂ =
      WithLp.toLp 2 ![82 / 75, 151 / 75] := erratum3_ex2_discrepancies.2.2.2.2.2.2.2.2.1
  have hRf2 : arCanonicalReconstruct isARFrameWithBounds_ex1 c₂ =
      WithLp.toLp 2 ![17 / 15, 29 / 15] := by
    rw [arCanonicalReconstruct_ex1_apply, hc₂0, hc₂1, hc₂2]
    ext j
    fin_cases j <;> norm_num
  have hnorm1 : ‖(arCanonicalReconstruct isARFrameWithBounds_ex1 - Sinv ∘L E.adjoint) c₂ -
      ex2Signal‖ = Real.sqrt 2 / 15 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hN2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, div_pow, Real.sq_sqrt (by norm_num)]
    simp [ex2Signal]
    norm_num
  have hnorm2 : ‖arCanonicalReconstruct isARFrameWithBounds_ex1 c₂ - ex2Signal‖ =
      Real.sqrt 5 / 15 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hRf2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, div_pow, Real.sq_sqrt (by norm_num)]
    simp [ex2Signal]
    norm_num
  refine ⟨hnorm1, hnorm2, ?_⟩
  rw [hnorm1, hnorm2]
  exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (by norm_num)

end Example2Perturbation

end Papers.arxiv_2608_18879
