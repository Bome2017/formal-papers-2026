module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanfei Xiang, "Neural operator
   preconditioning from mixed dataset for the Helmholtz equations: Application to transcranial
   ultrasound", arXiv:2607.16906, https://arxiv.org/abs/2607.16906. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# U-Net Neural Operator Preconditioner Architecture

This module formalizes Section 3.1 of Yanfei Xiang, *"Neural operator preconditioning from mixed
dataset for the Helmholtz equations: Application to transcranial ultrasound"* (`arXiv:2607.16906`),
covering:

1. **2D Tensor Reshape Isometries**: `complexGridToChannelsEquiv`, `realGridToChannelEquiv`,
   `packUNetInput`, and `unpackUNetOutput` convert discrete `N × N` fields
   `(b, c, σ) ∈ ℂ^{N^2} × ℝ^{N^2} × ℂ^{N^2}` into `5 × N × N` image-like tensors and `2 × N × N`
   output tensors back into `ℂ^{N^2}`, with linearity, bijectivity, continuity, and exact
   Euclidean norm-squared preservation.
2. **2D Convolution, Transposed Convolution, BatchNorm2D, and PReLU**: spatial output-dimension
   arithmetic (including halving/doubling for `(kSize, stride, padding) = (8, 2, 3)`),
   `Conv2DLayer`, `ConvT2DLayer` (with exact zero-bias adjoint duality), `BatchNorm2D`, and
   `prelu` / `prelu2D` with continuity and one-sided derivatives.
3. **Recursive Depth-`d` 2D U-Net Operator**: `UNetCore` and `UNet2D` with skip connections,
   hyperparameter specifications, exact grid-size preservation on `(2^depth * h) × (2^depth * w)`
   domains (including `64 × 64` and `512 × 512`), parameter-count independence from grid size `N`,
   the nonlinear preconditioner operator `UNet2D.precondOp`, continuity, and concrete non-vacuity
   witnesses.

## Main declarations

- Tensor reshape isometries: `complexGridToChannelsEquiv`, `realGridToChannelEquiv`,
  `packUNetInput`, `unpackUNetOutput`, `sum_norm_sq_complexGridToChannelsEquiv`,
  `sum_sq_realGridToChannelEquiv`, `sum_norm_sq_packUNetInput`, `sum_norm_sq_unpackUNetOutput`.
- Layers and activations: `conv2DOutDim`, `convT2DOutDim`, `conv2DOutDim_eight_two_three`,
  `convT2DOutDim_eight_two_three`, `Conv2DLayer`, `ConvT2DLayer`,
  `ConvT2DLayer.inner_conv2D_eq_inner_convT2D`, `BatchNorm2D`, `prelu`, `prelu2D`.
- Architecture and operators: `UNetHyperparameters`, `TrainingHyperparameters`, `UNetCore`,
  `UNet2D`, `unetCoreOutDim_eight_two_three_pow_two`, `unet2DOutDim_eight_two_three_pow_two`,
  `UNet2D.paramCount_eq`, `UNet2D.precondOp`, `UNet2D.precondOperator`, `UNet2D.precondCurried`,
  `UNet2D.continuous_precondOp`, `UNet2D.precondOp_eq_inv_mulVec_of_relativeResidualSq_eq_zero`,
  `tableExampleUNet`, `tableExampleUNet_witness`.

## Source correspondence

From `headct.tex` (Section 3.1):

- Eqs. `eq:operator`, `eq:operator_approximation`, `eq:nn_operator`: `OperatorInput`,
  `UNet2D.precondOperator`, `UNet2D.precondOp`, `UNet2D.precondCurried`,
  `UNet2D.relativeResidualSq`, `UNet2D.precondOp_eq_inv_mulVec_of_relativeResidualSq_eq_zero`.
- Tables `tab:model_hyperparameters`, `tab:training_hyperparameters`:
  `UNetHyperparameters`, `tableModelHyperparameters`, `TrainingHyperparameters`,
  `tableTrainingHyperparameters`, `tableExampleUNet`, `tableExampleUNet_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16906

/-! ### 1. 2D Tensor Reshape Isometries -/

section TensorReshape

/-- Recast a discrete complex field `z : Fin (N * N) → ℂ` as a `2 × N × N` real tensor
containing its real part (channel `0`) and imaginary part (channel `1`). -/
noncomputable def complexGridToChannelsEquiv (N : ℕ) :
    (Fin (N * N) → ℂ) ≃ₗ[ℝ] (Fin 2 → Fin N → Fin N → ℝ) where
  toFun z c r col :=
    let w := z (finProdFinEquiv (r, col))
    if c = 0 then w.re else w.im
  invFun t i :=
    let rc := finProdFinEquiv.symm i
    ⟨t 0 rc.1 rc.2, t 1 rc.1 rc.2⟩
  left_inv z := by
    funext i
    exact congrArg z (finProdFinEquiv.apply_symm_apply i)
  right_inv t := by
    funext c r col
    fin_cases c
    · change t 0 (finProdFinEquiv.symm (finProdFinEquiv (r, col))).1
        (finProdFinEquiv.symm (finProdFinEquiv (r, col))).2 = t 0 r col
      rw [finProdFinEquiv.symm_apply_apply]
    · change t 1 (finProdFinEquiv.symm (finProdFinEquiv (r, col))).1
        (finProdFinEquiv.symm (finProdFinEquiv (r, col))).2 = t 1 r col
      rw [finProdFinEquiv.symm_apply_apply]
  map_add' z₁ z₂ := by
    funext c r col
    fin_cases c <;> simp
  map_smul' a z := by
    funext c r col
    fin_cases c <;> simp

@[simp, grind =]
lemma complexGridToChannelsEquiv_apply_zero {N : ℕ} (z : Fin (N * N) → ℂ) (r col : Fin N) :
    complexGridToChannelsEquiv N z 0 r col = (z (finProdFinEquiv (r, col))).re :=
  rfl

@[simp, grind =]
lemma complexGridToChannelsEquiv_apply_one {N : ℕ} (z : Fin (N * N) → ℂ) (r col : Fin N) :
    complexGridToChannelsEquiv N z 1 r col = (z (finProdFinEquiv (r, col))).im :=
  rfl

lemma complexGridToChannelsEquiv_symm_apply {N : ℕ} (t : Fin 2 → Fin N → Fin N → ℝ)
    (i : Fin (N * N)) :
    (complexGridToChannelsEquiv N).symm t i =
      ⟨t 0 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2,
       t 1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2⟩ :=
  rfl

/-- `complexGridToChannelsEquiv` preserves the squared Euclidean norm across grid points. -/
theorem sum_norm_sq_complexGridToChannelsEquiv (N : ℕ) (z : Fin (N * N) → ℂ) :
    ∑ i : Fin (N * N), ‖z i‖ ^ 2 =
      ∑ c : Fin 2, ∑ r : Fin N, ∑ col : Fin N,
        (complexGridToChannelsEquiv N z c r col) ^ 2 := by
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun rc : Fin N × Fin N ↦ ‖z (finProdFinEquiv rc)‖ ^ 2)
    (fun i : Fin (N * N) ↦ ‖z i‖ ^ 2) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, complexGridToChannelsEquiv_apply_zero,
    complexGridToChannelsEquiv_apply_one]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun col _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- Recast a discrete real velocity field `c : Fin (N * N) → ℝ` as a `1 × N × N` real tensor. -/
def realGridToChannelEquiv (N : ℕ) :
    (Fin (N * N) → ℝ) ≃ₗ[ℝ] (Fin 1 → Fin N → Fin N → ℝ) where
  toFun c _ r col := c (finProdFinEquiv (r, col))
  invFun t i := t 0 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv c := by
    funext i
    exact congrArg c (finProdFinEquiv.apply_symm_apply i)
  right_inv t := by
    funext ch r col
    rw [Fin.eq_zero ch]
    change t 0 (finProdFinEquiv.symm (finProdFinEquiv (r, col))).1
      (finProdFinEquiv.symm (finProdFinEquiv (r, col))).2 = t 0 r col
    rw [finProdFinEquiv.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
lemma realGridToChannelEquiv_apply {N : ℕ} (c : Fin (N * N) → ℝ) (ch : Fin 1) (r col : Fin N) :
    realGridToChannelEquiv N c ch r col = c (finProdFinEquiv (r, col)) :=
  rfl

/-- `realGridToChannelEquiv` preserves the squared Euclidean norm across grid points. -/
theorem sum_sq_realGridToChannelEquiv (N : ℕ) (c : Fin (N * N) → ℝ) :
    ∑ i : Fin (N * N), (c i) ^ 2 =
      ∑ ch : Fin 1, ∑ r : Fin N, ∑ col : Fin N, (realGridToChannelEquiv N c ch r col) ^ 2 := by
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun rc : Fin N × Fin N ↦ (c (finProdFinEquiv rc)) ^ 2)
    (fun i : Fin (N * N) ↦ (c i) ^ 2) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp

/-- Concatenate `(b, c, σ) ∈ ℂ^{N²} × ℝ^{N²} × ℂ^{N²}` along the channel axis into a
`5 × N × N` real tensor `(b.re, b.im, c, σ.re, σ.im)`. -/
noncomputable def packUNetInput (N : ℕ) :
    ((Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ)) ≃ₗ[ℝ]
      (Fin 5 → Fin N → Fin N → ℝ) where
  toFun p ch r col :=
    match ch with
    | ⟨0, _⟩ => complexGridToChannelsEquiv N p.1 0 r col
    | ⟨1, _⟩ => complexGridToChannelsEquiv N p.1 1 r col
    | ⟨2, _⟩ => realGridToChannelEquiv N p.2.1 0 r col
    | ⟨3, _⟩ => complexGridToChannelsEquiv N p.2.2 0 r col
    | ⟨4, _⟩ => complexGridToChannelsEquiv N p.2.2 1 r col
  invFun t :=
    ((complexGridToChannelsEquiv N).symm (fun k r col ↦ if k = 0 then t 0 r col else t 1 r col),
     (realGridToChannelEquiv N).symm (fun _ r col ↦ t 2 r col),
     (complexGridToChannelsEquiv N).symm (fun k r col ↦ if k = 0 then t 3 r col else t 4 r col))
  left_inv p := by
    rcases p with ⟨b, c, σ⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · convert (complexGridToChannelsEquiv N).symm_apply_apply b using 2
      funext k
      fin_cases k <;> rfl
    · exact (realGridToChannelEquiv N).symm_apply_apply c
    · convert (complexGridToChannelsEquiv N).symm_apply_apply σ using 2
      funext k
      fin_cases k <;> rfl
  right_inv t := by
    funext ch r col
    fin_cases ch
    · simpa using congrArg (fun f ↦ f 0 r col) ((complexGridToChannelsEquiv N).apply_symm_apply
        (fun k r col ↦ if k = 0 then t 0 r col else t 1 r col))
    · simpa using congrArg (fun f ↦ f 1 r col) ((complexGridToChannelsEquiv N).apply_symm_apply
        (fun k r col ↦ if k = 0 then t 0 r col else t 1 r col))
    · exact congrArg (fun f ↦ f 0 r col) ((realGridToChannelEquiv N).apply_symm_apply _)
    · simpa using congrArg (fun f ↦ f 0 r col) ((complexGridToChannelsEquiv N).apply_symm_apply
        (fun k r col ↦ if k = 0 then t 3 r col else t 4 r col))
    · simpa using congrArg (fun f ↦ f 1 r col) ((complexGridToChannelsEquiv N).apply_symm_apply
        (fun k r col ↦ if k = 0 then t 3 r col else t 4 r col))
  map_add' p q := by
    funext ch r col
    fin_cases ch <;> simp
  map_smul' a p := by
    funext ch r col
    fin_cases ch <;> simp

@[simp, grind =]
lemma packUNetInput_apply_zero {N : ℕ}
    (p : (Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ)) (r col : Fin N) :
    packUNetInput N p 0 r col = complexGridToChannelsEquiv N p.1 0 r col :=
  rfl

@[simp, grind =]
lemma packUNetInput_apply_one {N : ℕ}
    (p : (Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ)) (r col : Fin N) :
    packUNetInput N p 1 r col = complexGridToChannelsEquiv N p.1 1 r col :=
  rfl

@[simp, grind =]
lemma packUNetInput_apply_two {N : ℕ}
    (p : (Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ)) (r col : Fin N) :
    packUNetInput N p 2 r col = realGridToChannelEquiv N p.2.1 0 r col :=
  rfl

@[simp, grind =]
lemma packUNetInput_apply_three {N : ℕ}
    (p : (Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ)) (r col : Fin N) :
    packUNetInput N p 3 r col = complexGridToChannelsEquiv N p.2.2 0 r col :=
  rfl

@[simp, grind =]
lemma packUNetInput_apply_four {N : ℕ}
    (p : (Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ)) (r col : Fin N) :
    packUNetInput N p 4 r col = complexGridToChannelsEquiv N p.2.2 1 r col :=
  rfl

/-- Unpack a `2 × N × N` real network output tensor back into a complex field `Fin (N * N) → ℂ`. -/
noncomputable def unpackUNetOutput (N : ℕ) :
    (Fin 2 → Fin N → Fin N → ℝ) ≃ₗ[ℝ] (Fin (N * N) → ℂ) :=
  (complexGridToChannelsEquiv N).symm

lemma packUNetInput_bijective (N : ℕ) : Function.Bijective (packUNetInput N) :=
  (packUNetInput N).bijective

lemma packUNetInput_add (N : ℕ)
    (p q : (Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ)) :
    packUNetInput N (p + q) = packUNetInput N p + packUNetInput N q :=
  (packUNetInput N).map_add p q

lemma packUNetInput_smul (N : ℕ) (a : ℝ)
    (p : (Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ)) :
    packUNetInput N (a • p) = a • packUNetInput N p :=
  (packUNetInput N).map_smul a p

lemma unpackUNetOutput_bijective (N : ℕ) : Function.Bijective (unpackUNetOutput N) :=
  (unpackUNetOutput N).bijective

lemma unpackUNetOutput_add (N : ℕ) (x y : Fin 2 → Fin N → Fin N → ℝ) :
    unpackUNetOutput N (x + y) = unpackUNetOutput N x + unpackUNetOutput N y :=
  (unpackUNetOutput N).map_add x y

lemma unpackUNetOutput_smul (N : ℕ) (a : ℝ) (x : Fin 2 → Fin N → Fin N → ℝ) :
    unpackUNetOutput N (a • x) = a • unpackUNetOutput N x :=
  (unpackUNetOutput N).map_smul a x

/-- Continuity of `complexGridToChannelsEquiv`. -/
theorem continuous_complexGridToChannelsEquiv (N : ℕ) :
    Continuous (complexGridToChannelsEquiv N) := by
  refine continuous_pi fun c ↦ continuous_pi fun r ↦ continuous_pi fun col ↦ ?_
  fin_cases c
  · exact Complex.continuous_re.comp (continuous_apply (finProdFinEquiv (r, col)))
  · exact Complex.continuous_im.comp (continuous_apply (finProdFinEquiv (r, col)))

/-- Continuity of `realGridToChannelEquiv`. -/
theorem continuous_realGridToChannelEquiv (N : ℕ) :
    Continuous (realGridToChannelEquiv N) :=
  continuous_pi fun _ ↦ continuous_pi fun r ↦ continuous_pi fun col ↦
    continuous_apply (finProdFinEquiv (r, col))

/-- Continuity of `packUNetInput`. -/
theorem continuous_packUNetInput (N : ℕ) :
    Continuous (packUNetInput N) := by
  refine continuous_pi fun ch ↦ continuous_pi fun r ↦ continuous_pi fun col ↦ ?_
  fin_cases ch
  · change Continuous fun p : (Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ) ↦
      complexGridToChannelsEquiv N p.1 0 r col
    exact (continuous_apply col).comp ((continuous_apply r).comp
      ((continuous_apply 0).comp ((continuous_complexGridToChannelsEquiv N).comp continuous_fst)))
  · change Continuous fun p : (Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ) ↦
      complexGridToChannelsEquiv N p.1 1 r col
    exact (continuous_apply col).comp ((continuous_apply r).comp
      ((continuous_apply 1).comp ((continuous_complexGridToChannelsEquiv N).comp continuous_fst)))
  · change Continuous fun p : (Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ) ↦
      realGridToChannelEquiv N p.2.1 0 r col
    exact (continuous_apply col).comp ((continuous_apply r).comp
      ((continuous_apply 0).comp
        ((continuous_realGridToChannelEquiv N).comp (continuous_fst.comp continuous_snd))))
  · change Continuous fun p : (Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ) ↦
      complexGridToChannelsEquiv N p.2.2 0 r col
    exact (continuous_apply col).comp ((continuous_apply r).comp
      ((continuous_apply 0).comp
        ((continuous_complexGridToChannelsEquiv N).comp (continuous_snd.comp continuous_snd))))
  · change Continuous fun p : (Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ) ↦
      complexGridToChannelsEquiv N p.2.2 1 r col
    exact (continuous_apply col).comp ((continuous_apply r).comp
      ((continuous_apply 1).comp
        ((continuous_complexGridToChannelsEquiv N).comp (continuous_snd.comp continuous_snd))))

/-- Continuity of `unpackUNetOutput`. -/
theorem continuous_unpackUNetOutput (N : ℕ) :
    Continuous (unpackUNetOutput N) := by
  refine continuous_pi fun i ↦ ?_
  have hre : Continuous fun t : Fin 2 → Fin N → Fin N → ℝ ↦
      ((t 0 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_apply (finProdFinEquiv.symm i).2).comp
      ((continuous_apply (finProdFinEquiv.symm i).1).comp (continuous_apply 0)))
  have him : Continuous fun t : Fin 2 → Fin N → Fin N → ℝ ↦
      ((t 1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 : ℝ) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp ((continuous_apply (finProdFinEquiv.symm i).2).comp
      ((continuous_apply (finProdFinEquiv.symm i).1).comp (continuous_apply 1)))).mul
      continuous_const
  have hfun : (fun t : Fin 2 → Fin N → Fin N → ℝ ↦ unpackUNetOutput N t i) =
      fun t ↦ (t 0 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 : ℂ) +
        (t 1 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 : ℂ) * Complex.I := by
    funext t
    apply Complex.ext
    · simp [unpackUNetOutput, complexGridToChannelsEquiv_symm_apply]
    · simp [unpackUNetOutput, complexGridToChannelsEquiv_symm_apply]
  rw [hfun]
  exact hre.add him

/-- `packUNetInput` is a Euclidean norm-squared isometry from `ℂ^{N²} × ℝ^{N²} × ℂ^{N²}` onto
`5 × N × N` real tensors. -/
theorem sum_norm_sq_packUNetInput (N : ℕ)
    (p : (Fin (N * N) → ℂ) × (Fin (N * N) → ℝ) × (Fin (N * N) → ℂ)) :
    (∑ i : Fin (N * N), ‖p.1 i‖ ^ 2) +
      (∑ i : Fin (N * N), (p.2.1 i) ^ 2) +
      (∑ i : Fin (N * N), ‖p.2.2 i‖ ^ 2) =
      ∑ ch : Fin 5, ∑ r : Fin N, ∑ col : Fin N, (packUNetInput N p ch r col) ^ 2 := by
  rw [sum_norm_sq_complexGridToChannelsEquiv N p.1,
      sum_sq_realGridToChannelEquiv N p.2.1,
      sum_norm_sq_complexGridToChannelsEquiv N p.2.2]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_five, packUNetInput_apply_zero,
    packUNetInput_apply_one, packUNetInput_apply_two, packUNetInput_apply_three,
    packUNetInput_apply_four]
  ring

/-- `unpackUNetOutput` preserves the squared Euclidean norm from `2 × N × N` real tensors onto
`ℂ^{N²}`. -/
theorem sum_norm_sq_unpackUNetOutput (N : ℕ) (y : Fin 2 → Fin N → Fin N → ℝ) :
    ∑ i : Fin (N * N), ‖unpackUNetOutput N y i‖ ^ 2 =
      ∑ c : Fin 2, ∑ r : Fin N, ∑ col : Fin N, (y c r col) ^ 2 := by
  have h := sum_norm_sq_complexGridToChannelsEquiv N (unpackUNetOutput N y)
  simpa [unpackUNetOutput] using h

@[simp, grind =]
lemma unpackUNetOutput_complexGridToChannelsEquiv (N : ℕ) (z : Fin (N * N) → ℂ) :
    unpackUNetOutput N (complexGridToChannelsEquiv N z) = z :=
  (complexGridToChannelsEquiv N).symm_apply_apply z

@[simp, grind =]
lemma complexGridToChannelsEquiv_unpackUNetOutput (N : ℕ) (y : Fin 2 → Fin N → Fin N → ℝ) :
    complexGridToChannelsEquiv N (unpackUNetOutput N y) = y :=
  (complexGridToChannelsEquiv N).apply_symm_apply y

end TensorReshape

/-! ### 2. 2D Convolution, Transposed Convolution, BatchNorm2D, and PReLU -/

section Layers

/-- Spatial output dimension for 2D convolution with input extent `H`, kernel size `kSize`,
`stride`, and symmetric zero-padding `padding`. -/
def conv2DOutDim (H kSize stride padding : ℕ) : ℕ :=
  (H + 2 * padding - kSize) / stride + 1

/-- Spatial output dimension for 2D transposed convolution with input extent `H`, kernel size
`kSize`, `stride`, and `padding`. -/
def convT2DOutDim (H kSize stride padding : ℕ) : ℕ :=
  (H - 1) * stride + kSize - 2 * padding

lemma conv2DOutDim_def (H kSize stride padding : ℕ) :
    conv2DOutDim H kSize stride padding = (H + 2 * padding - kSize) / stride + 1 :=
  rfl

lemma convT2DOutDim_def (H kSize stride padding : ℕ) :
    convT2DOutDim H kSize stride padding = (H - 1) * stride + kSize - 2 * padding :=
  rfl

/-- Exact spatial halving for convolution hyperparameters `(kSize, stride, padding) = (8, 2, 3)`. -/
@[simp, grind =]
theorem conv2DOutDim_eight_two_three {h : ℕ} (hh : 1 ≤ h) :
    conv2DOutDim (2 * h) 8 2 3 = h := by
  unfold conv2DOutDim
  omega

/-- Exact spatial doubling for transposed-convolution hyperparameters `(8, 2, 3)`. -/
@[simp, grind =]
theorem convT2DOutDim_eight_two_three {h : ℕ} (hh : 1 ≤ h) :
    convT2DOutDim h 8 2 3 = 2 * h := by
  unfold convT2DOutDim
  omega

/-- Round-trip downsampling followed by transposed upsampling preserves `2 * h` for `(8, 2, 3)`. -/
theorem convT2DOutDim_conv2DOutDim_eight_two_three {h : ℕ} (hh : 1 ≤ h) :
    convT2DOutDim (conv2DOutDim (2 * h) 8 2 3) 8 2 3 = 2 * h := by
  rw [conv2DOutDim_eight_two_three hh, convT2DOutDim_eight_two_three hh]

/-- Pointwise `1 × 1` convolution (`stride = 1, padding = 0`) preserves every positive extent. -/
@[simp, grind =]
theorem conv2DOutDim_one_one_zero {h : ℕ} (hh : 1 ≤ h) :
    conv2DOutDim h 1 1 0 = h := by
  unfold conv2DOutDim
  omega

/-- Same-size `3 × 3` convolution (`stride = 1, padding = 1`) preserves every positive extent. -/
@[simp, grind =]
theorem conv2DOutDim_three_one_one {h : ℕ} (hh : 1 ≤ h) :
    conv2DOutDim h 3 1 1 = h := by
  unfold conv2DOutDim
  omega

/-- Zero-padded lookup in an `H × W` slice at shifted integer-like index `(r * stride + kr - pad,
c * stride + kc - pad)`. -/
def zeroPadSample2D {H W : ℕ} (stride padding : ℕ) (x : Fin H → Fin W → ℝ)
    (r kr c kc : ℕ) : ℝ :=
  if hr : padding ≤ r * stride + kr ∧ r * stride + kr - padding < H then
    if hc : padding ≤ c * stride + kc ∧ c * stride + kc - padding < W then
      x ⟨r * stride + kr - padding, hr.2⟩ ⟨c * stride + kc - padding, hc.2⟩
    else 0
  else 0

lemma zeroPadSample2D_zero {H W : ℕ} (stride padding r kr c kc : ℕ) :
    zeroPadSample2D stride padding (0 : Fin H → Fin W → ℝ) r kr c kc = 0 := by
  unfold zeroPadSample2D
  split_ifs <;> rfl

lemma zeroPadSample2D_add {H W : ℕ} (stride padding : ℕ) (x y : Fin H → Fin W → ℝ)
    (r kr c kc : ℕ) :
    zeroPadSample2D stride padding (x + y) r kr c kc =
      zeroPadSample2D stride padding x r kr c kc +
        zeroPadSample2D stride padding y r kr c kc := by
  unfold zeroPadSample2D
  split_ifs <;> simp

lemma zeroPadSample2D_smul {H W : ℕ} (stride padding : ℕ) (a : ℝ) (x : Fin H → Fin W → ℝ)
    (r kr c kc : ℕ) :
    zeroPadSample2D stride padding (a • x) r kr c kc =
      a * zeroPadSample2D stride padding x r kr c kc := by
  unfold zeroPadSample2D
  split_ifs <;> simp

lemma continuous_zeroPadSample2D {H W : ℕ} (stride padding r kr c kc : ℕ) :
    Continuous (fun x : Fin H → Fin W → ℝ ↦ zeroPadSample2D stride padding x r kr c kc) := by
  unfold zeroPadSample2D
  split_ifs with hr hc
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const
  · exact continuous_const

/-- 2D convolutional layer with `inCh` input channels, `outCh` output channels, and square
`kSize × kSize` kernels plus per-output-channel biases. -/
@[ext]
structure Conv2DLayer (inCh outCh kSize : ℕ) where
  /-- Convolution kernel tensor of shape `outCh × inCh × kSize × kSize`. -/
  kernel : Fin outCh → Fin inCh → Fin kSize → Fin kSize → ℝ
  /-- Per-output-channel bias vector. -/
  bias : Fin outCh → ℝ

namespace Conv2DLayer

/-- Number of trainable parameters `outCh * (inCh * kSize * kSize + 1)` in a `Conv2DLayer`. -/
def paramCount {inCh outCh kSize : ℕ} : Conv2DLayer inCh outCh kSize → ℕ
  | _ => outCh * (inCh * kSize * kSize + 1)

@[simp, grind =]
lemma paramCount_eq {inCh outCh kSize : ℕ} (L : Conv2DLayer inCh outCh kSize) :
    L.paramCount = outCh * (inCh * kSize * kSize + 1) :=
  rfl

/-- Zero-padded 2D cross-correlation evaluation mapping `(Fin inCh → Fin H → Fin W → ℝ)` to
`Fin outCh → Fin (conv2DOutDim H kSize stride padding) →
Fin (conv2DOutDim W kSize stride padding) → ℝ`. -/
def eval {inCh outCh kSize : ℕ} (L : Conv2DLayer inCh outCh kSize) (stride padding : ℕ)
    {H W : ℕ} (x : Fin inCh → Fin H → Fin W → ℝ) :
    Fin outCh → Fin (conv2DOutDim H kSize stride padding) →
      Fin (conv2DOutDim W kSize stride padding) → ℝ :=
  fun oc r c ↦ L.bias oc +
    ∑ ic : Fin inCh, ∑ kr : Fin kSize, ∑ kc : Fin kSize,
      L.kernel oc ic kr kc * zeroPadSample2D stride padding (x ic) r.1 kr.1 c.1 kc.1

@[simp, grind =]
lemma eval_apply {inCh outCh kSize : ℕ} (L : Conv2DLayer inCh outCh kSize) (stride padding : ℕ)
    {H W : ℕ} (x : Fin inCh → Fin H → Fin W → ℝ) (oc : Fin outCh)
    (r : Fin (conv2DOutDim H kSize stride padding))
    (c : Fin (conv2DOutDim W kSize stride padding)) :
    L.eval stride padding x oc r c = L.bias oc +
      ∑ ic : Fin inCh, ∑ kr : Fin kSize, ∑ kc : Fin kSize,
        L.kernel oc ic kr kc * zeroPadSample2D stride padding (x ic) r.1 kr.1 c.1 kc.1 :=
  rfl

/-- With zero bias, `Conv2DLayer.eval` maps zero tensor to zero. -/
theorem eval_zero_zero_bias {inCh outCh kSize stride padding H W : ℕ}
    {L : Conv2DLayer inCh outCh kSize} (hb : L.bias = 0) :
    L.eval stride padding (0 : Fin inCh → Fin H → Fin W → ℝ) = 0 := by
  ext oc r c
  simp [hb, zeroPadSample2D_zero]

/-- With zero bias, `Conv2DLayer.eval` preserves tensor addition. -/
theorem eval_add_zero_bias {inCh outCh kSize stride padding H W : ℕ}
    {L : Conv2DLayer inCh outCh kSize} (hb : L.bias = 0) (x y : Fin inCh → Fin H → Fin W → ℝ) :
    L.eval stride padding (x + y) =
      L.eval stride padding x + L.eval stride padding y := by
  ext oc r c
  simp only [eval_apply, hb, Pi.zero_apply, zero_add, Pi.add_apply, zeroPadSample2D_add,
    mul_add, Finset.sum_add_distrib]

/-- With zero bias, `Conv2DLayer.eval` preserves scalar multiplication. -/
theorem eval_smul_zero_bias {inCh outCh kSize stride padding H W : ℕ}
    {L : Conv2DLayer inCh outCh kSize} (hb : L.bias = 0) (a : ℝ)
    (x : Fin inCh → Fin H → Fin W → ℝ) :
    L.eval stride padding (a • x) = a • L.eval stride padding x := by
  ext oc r c
  simp only [eval_apply, hb, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul,
    zeroPadSample2D_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ic _ ↦ Finset.sum_congr rfl fun kr _ ↦
    Finset.sum_congr rfl fun kc _ ↦ ?_
  ring

private lemma continuous_finset_sum_pi {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hfun : (fun a ↦ ∑ j ∈ insert i s, f j a) =
        fun a ↦ f i a + ∑ j ∈ s, f j a := by
      funext a
      exact Finset.sum_insert hi
    rw [hfun]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `Conv2DLayer.eval` is continuous in the input tensor `x`. -/
theorem continuous_eval {inCh outCh kSize stride padding H W : ℕ}
    (L : Conv2DLayer inCh outCh kSize) :
    Continuous (L.eval stride padding (H := H) (W := W)) := by
  refine continuous_pi fun oc ↦ continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
  refine continuous_const.add (continuous_finset_sum_pi _ fun ic _ ↦
    continuous_finset_sum_pi _ fun kr _ ↦ continuous_finset_sum_pi _ fun kc _ ↦ ?_)
  exact continuous_const.mul
    ((continuous_zeroPadSample2D stride padding r.1 kr.1 c.1 kc.1).comp (continuous_apply ic))

end Conv2DLayer

/-- 2D transposed convolutional layer with `inCh` input channels, `outCh` output channels, and
square `kSize × kSize` kernels plus per-output-channel biases. -/
@[ext]
structure ConvT2DLayer (inCh outCh kSize : ℕ) where
  /-- Transposed convolution kernel tensor of shape `inCh × outCh × kSize × kSize`. -/
  kernel : Fin inCh → Fin outCh → Fin kSize → Fin kSize → ℝ
  /-- Per-output-channel bias vector. -/
  bias : Fin outCh → ℝ

namespace ConvT2DLayer

/-- Number of trainable parameters `inCh * outCh * kSize * kSize + outCh` in a `ConvT2DLayer`. -/
def paramCount {inCh outCh kSize : ℕ} : ConvT2DLayer inCh outCh kSize → ℕ
  | _ => inCh * outCh * kSize * kSize + outCh

@[simp, grind =]
lemma paramCount_eq {inCh outCh kSize : ℕ} (L : ConvT2DLayer inCh outCh kSize) :
    L.paramCount = inCh * outCh * kSize * kSize + outCh :=
  rfl

/-- Strided transposed 2D convolution scattering each input entry `(r, c)` by
`(r * stride + kr - padding, c * stride + kc - padding)` within the output bounds. -/
def eval {inCh outCh kSize : ℕ} (L : ConvT2DLayer inCh outCh kSize) (stride padding : ℕ)
    {H W : ℕ} (x : Fin inCh → Fin H → Fin W → ℝ) :
    Fin outCh → Fin (convT2DOutDim H kSize stride padding) →
      Fin (convT2DOutDim W kSize stride padding) → ℝ :=
  fun oc ro co ↦ L.bias oc +
    ∑ ic : Fin inCh, ∑ r : Fin H, ∑ c : Fin W, ∑ kr : Fin kSize, ∑ kc : Fin kSize,
      if padding ≤ r.1 * stride + kr.1 ∧ r.1 * stride + kr.1 - padding = ro.1 ∧
         padding ≤ c.1 * stride + kc.1 ∧ c.1 * stride + kc.1 - padding = co.1
      then L.kernel ic oc kr kc * x ic r c
      else 0

@[simp, grind =]
lemma eval_apply {inCh outCh kSize : ℕ} (L : ConvT2DLayer inCh outCh kSize) (stride padding : ℕ)
    {H W : ℕ} (x : Fin inCh → Fin H → Fin W → ℝ) (oc : Fin outCh)
    (ro : Fin (convT2DOutDim H kSize stride padding))
    (co : Fin (convT2DOutDim W kSize stride padding)) :
    L.eval stride padding x oc ro co = L.bias oc +
      ∑ ic : Fin inCh, ∑ r : Fin H, ∑ c : Fin W, ∑ kr : Fin kSize, ∑ kc : Fin kSize,
        if padding ≤ r.1 * stride + kr.1 ∧ r.1 * stride + kr.1 - padding = ro.1 ∧
           padding ≤ c.1 * stride + kc.1 ∧ c.1 * stride + kc.1 - padding = co.1
        then L.kernel ic oc kr kc * x ic r c
        else 0 :=
  rfl

/-- With zero bias, `ConvT2DLayer.eval` maps zero tensor to zero. -/
theorem eval_zero_zero_bias {inCh outCh kSize stride padding H W : ℕ}
    {L : ConvT2DLayer inCh outCh kSize} (hb : L.bias = 0) :
    L.eval stride padding (0 : Fin inCh → Fin H → Fin W → ℝ) = 0 := by
  ext oc ro co
  simp [hb]

/-- With zero bias, `ConvT2DLayer.eval` preserves tensor addition. -/
theorem eval_add_zero_bias {inCh outCh kSize stride padding H W : ℕ}
    {L : ConvT2DLayer inCh outCh kSize} (hb : L.bias = 0) (x y : Fin inCh → Fin H → Fin W → ℝ) :
    L.eval stride padding (x + y) =
      L.eval stride padding x + L.eval stride padding y := by
  ext oc ro co
  simp only [eval_apply, hb, Pi.zero_apply, zero_add, Pi.add_apply]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ic _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun kr _ ↦
    Finset.sum_congr rfl fun kc _ ↦ ?_
  split_ifs <;> ring

/-- With zero bias, `ConvT2DLayer.eval` preserves scalar multiplication. -/
theorem eval_smul_zero_bias {inCh outCh kSize stride padding H W : ℕ}
    {L : ConvT2DLayer inCh outCh kSize} (hb : L.bias = 0) (a : ℝ)
    (x : Fin inCh → Fin H → Fin W → ℝ) :
    L.eval stride padding (a • x) = a • L.eval stride padding x := by
  ext oc ro co
  simp only [eval_apply, hb, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ic _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun kr _ ↦
    Finset.sum_congr rfl fun kc _ ↦ ?_
  split_ifs <;> ring

/-- `ConvT2DLayer.eval` is continuous in the input tensor `x`. -/
theorem continuous_eval {inCh outCh kSize stride padding H W : ℕ}
    (L : ConvT2DLayer inCh outCh kSize) :
    Continuous (L.eval stride padding (H := H) (W := W)) := by
  refine continuous_pi fun oc ↦ continuous_pi fun ro ↦ continuous_pi fun co ↦ ?_
  refine continuous_const.add (Conv2DLayer.continuous_finset_sum_pi _ fun ic _ ↦
    Conv2DLayer.continuous_finset_sum_pi _ fun r _ ↦
    Conv2DLayer.continuous_finset_sum_pi _ fun c _ ↦
    Conv2DLayer.continuous_finset_sum_pi _ fun kr _ ↦
    Conv2DLayer.continuous_finset_sum_pi _ fun kc _ ↦ ?_)
  split_ifs
  · exact continuous_const.mul ((continuous_apply c).comp ((continuous_apply r).comp
      (continuous_apply ic)))
  · exact continuous_const

/-- Exact zero-bias Hilbert-space adjointness between `Conv2DLayer` and `ConvT2DLayer` whenever
transposed output dimensions match the forward input dimensions `(H, W)`. -/
theorem inner_conv2D_eq_inner_convT2D {inCh outCh kSize stride padding H W : ℕ}
    (hH : convT2DOutDim (conv2DOutDim H kSize stride padding) kSize stride padding = H)
    (hW : convT2DOutDim (conv2DOutDim W kSize stride padding) kSize stride padding = W)
    (L : Conv2DLayer inCh outCh kSize) (hb : L.bias = 0)
    (x : Fin inCh → Fin H → Fin W → ℝ)
    (y : Fin outCh → Fin (conv2DOutDim H kSize stride padding) →
      Fin (conv2DOutDim W kSize stride padding) → ℝ) :
    let LT : ConvT2DLayer outCh inCh kSize := ⟨L.kernel, 0⟩
    (∑ oc, ∑ r, ∑ c, L.eval stride padding x oc r c * y oc r c) =
      ∑ ic, ∑ ri : Fin H, ∑ ci : Fin W,
        x ic ri ci * LT.eval stride padding y ic (ri.cast hH.symm) (ci.cast hW.symm) := by
  intro LT
  simp only [Conv2DLayer.eval_apply, ConvT2DLayer.eval_apply, LT, hb, Pi.zero_apply, zero_add]
  simp only [Finset.sum_mul, Finset.mul_sum]
  have hpt : ∀ (oc : Fin outCh)
      (r : Fin (conv2DOutDim H kSize stride padding))
      (c : Fin (conv2DOutDim W kSize stride padding))
      (ic : Fin inCh) (kr kc : Fin kSize),
      L.kernel oc ic kr kc * zeroPadSample2D stride padding (x ic) r.1 kr.1 c.1 kc.1 * y oc r c =
        ∑ ri : Fin H, ∑ ci : Fin W,
          if padding ≤ r.1 * stride + kr.1 ∧ r.1 * stride + kr.1 - padding = ri.1 ∧
             padding ≤ c.1 * stride + kc.1 ∧ c.1 * stride + kc.1 - padding = ci.1
          then x ic ri ci * (L.kernel oc ic kr kc * y oc r c)
          else 0 := by
    intro oc r c ic kr kc
    unfold zeroPadSample2D
    split_ifs with hr hc
    · rw [Finset.sum_eq_single ⟨r.1 * stride + kr.1 - padding, hr.2⟩]
      · rw [Finset.sum_eq_single ⟨c.1 * stride + kc.1 - padding, hc.2⟩]
        · simp only [hr.1, hc.1, and_self, ↓reduceIte]
          ring
        · intro ci _ hci
          have hne : c.1 * stride + kc.1 - padding ≠ ci.1 := by
            intro heq
            apply hci
            ext
            exact heq.symm
          simp [hne]
        · simp
      · intro ri _ hri
        refine Finset.sum_eq_zero fun ci _ ↦ ?_
        have hne : r.1 * stride + kr.1 - padding ≠ ri.1 := by
          intro heq
          apply hri
          ext
          exact heq.symm
        simp [hne]
      · simp
    · rw [mul_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun ri _ ↦ Finset.sum_eq_zero fun ci _ ↦ ?_
      split_ifs with hh
      · exfalso
        exact hc ⟨hh.2.2.1, hh.2.2.2 ▸ ci.2⟩
      · rfl
    · rw [mul_zero, zero_mul]
      symm
      refine Finset.sum_eq_zero fun ri _ ↦ Finset.sum_eq_zero fun ci _ ↦ ?_
      split_ifs with hh
      · exfalso
        exact hr ⟨hh.1, hh.2.1 ▸ ri.2⟩
      · rfl
  simp_rw [hpt]
  have hrhs_pt : ∀ (ic : Fin inCh) (ri : Fin H) (ci : Fin W) (oc : Fin outCh)
      (r : Fin (conv2DOutDim H kSize stride padding))
      (c : Fin (conv2DOutDim W kSize stride padding)) (kr kc : Fin kSize),
      x ic ri ci *
          (if padding ≤ r.1 * stride + kr.1 ∧
              r.1 * stride + kr.1 - padding = (ri.cast hH.symm).1 ∧
              padding ≤ c.1 * stride + kc.1 ∧
              c.1 * stride + kc.1 - padding = (ci.cast hW.symm).1
           then L.kernel oc ic kr kc * y oc r c else 0) =
        if padding ≤ r.1 * stride + kr.1 ∧ r.1 * stride + kr.1 - padding = ri.1 ∧
           padding ≤ c.1 * stride + kc.1 ∧ c.1 * stride + kc.1 - padding = ci.1
        then x ic ri ci * (L.kernel oc ic kr kc * y oc r c) else 0 := by
    intro ic ri ci oc r c kr kc
    simp only [Fin.val_cast]
    split_ifs <;> simp
  simp_rw [hrhs_pt]
  let e :
      (Fin outCh × Fin (conv2DOutDim H kSize stride padding) ×
        Fin (conv2DOutDim W kSize stride padding) × Fin inCh × Fin kSize × Fin kSize ×
        Fin H × Fin W) ≃
      (Fin inCh × Fin H × Fin W × Fin outCh ×
        Fin (conv2DOutDim H kSize stride padding) × Fin (conv2DOutDim W kSize stride padding) ×
        Fin kSize × Fin kSize) :=
    { toFun := fun p ↦
        (p.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2, p.1, p.2.1, p.2.2.1,
         p.2.2.2.2.1, p.2.2.2.2.2.1)
      invFun := fun q ↦
        (q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2,
         q.2.1, q.2.2.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

end ConvT2DLayer

/-- Two-dimensional batch normalization with per-channel affine parameters `(gamma, beta)` and
running statistics `(runningMean, runningVar)` with stability constant `eps`. -/
@[ext]
structure BatchNorm2D (C : ℕ) where
  /-- Per-channel learnable scale parameter. -/
  gamma : Fin C → ℝ
  /-- Per-channel learnable shift parameter. -/
  beta : Fin C → ℝ
  /-- Per-channel running mean statistic. -/
  runningMean : Fin C → ℝ
  /-- Per-channel running variance statistic. -/
  runningVar : Fin C → ℝ
  /-- Numerical stability constant added inside the square root. -/
  eps : ℝ

namespace BatchNorm2D

/-- Number of trainable affine parameters `2 * C` (`gamma` and `beta`). -/
def paramCount {C : ℕ} : BatchNorm2D C → ℕ
  | _ => 2 * C

@[simp, grind =]
lemma paramCount_eq {C : ℕ} (bn : BatchNorm2D C) : bn.paramCount = 2 * C :=
  rfl

/-- Evaluate `BatchNorm2D` channelwise on an input tensor `Fin C → Fin H → Fin W → ℝ`. -/
noncomputable def eval {C H W : ℕ} (bn : BatchNorm2D C) (x : Fin C → Fin H → Fin W → ℝ) :
    Fin C → Fin H → Fin W → ℝ :=
  fun c r col ↦
    bn.gamma c * ((x c r col - bn.runningMean c) / Real.sqrt (bn.runningVar c + bn.eps)) +
      bn.beta c

@[simp, grind =]
lemma eval_apply {C H W : ℕ} (bn : BatchNorm2D C) (x : Fin C → Fin H → Fin W → ℝ)
    (c : Fin C) (r : Fin H) (col : Fin W) :
    bn.eval x c r col =
      bn.gamma c * ((x c r col - bn.runningMean c) / Real.sqrt (bn.runningVar c + bn.eps)) +
        bn.beta c :=
  rfl

/-- `BatchNorm2D.eval` is continuous in `x` without side conditions on `runningVar` or `eps`. -/
theorem continuous_eval {C H W : ℕ} (bn : BatchNorm2D C) :
    Continuous (bn.eval (H := H) (W := W)) := by
  refine continuous_pi fun c ↦ continuous_pi fun r ↦ continuous_pi fun col ↦ ?_
  have hx : Continuous fun x : Fin C → Fin H → Fin W → ℝ ↦ x c r col :=
    (continuous_apply col).comp ((continuous_apply r).comp (continuous_apply c))
  exact (continuous_const.mul ((hx.sub continuous_const).div_const _)).add continuous_const

end BatchNorm2D

/-- Parametric ReLU activation `prelu α x = x` for `0 ≤ x` and `α * x` for `x < 0`. -/
noncomputable def prelu (α x : ℝ) : ℝ :=
  if 0 ≤ x then x else α * x

lemma prelu_def (α x : ℝ) : prelu α x = if 0 ≤ x then x else α * x :=
  rfl

@[simp, grind =]
theorem prelu_zero_param (x : ℝ) : prelu 0 x = max 0 x := by
  unfold prelu
  split_ifs with h
  · exact (max_eq_right h).symm
  · rw [zero_mul]
    exact (max_eq_left (le_of_not_ge h)).symm

@[simp, grind =]
theorem prelu_one_param (x : ℝ) : prelu 1 x = x := by
  unfold prelu
  split_ifs <;> ring

/-- Decomposition `prelu α x = max 0 x + α * min 0 x`. -/
theorem prelu_eq_max_add_mul_min (α x : ℝ) :
    prelu α x = max 0 x + α * min 0 x := by
  unfold prelu
  split_ifs with h
  · rw [max_eq_right h, min_eq_left h, mul_zero, add_zero]
  · have hle : x ≤ 0 := le_of_not_ge h
    rw [max_eq_left hle, min_eq_right hle, zero_add]

/-- `prelu α` is continuous on `ℝ` for every slope parameter `α`. -/
theorem continuous_prelu (α : ℝ) : Continuous (prelu α) := by
  have hfun : prelu α = fun x ↦ max 0 x + α * min 0 x :=
    funext (prelu_eq_max_add_mul_min α)
  rw [hfun]
  exact (continuous_const.max continuous_id).add
    (continuous_const.mul (continuous_const.min continuous_id))

/-- `prelu α` has derivative `1` at every strictly positive point. -/
theorem hasDerivAt_prelu_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (prelu α) 1 x := by
  refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  simp [prelu, le_of_lt hy]

/-- `prelu α` has derivative `α` at every strictly negative point. -/
theorem hasDerivAt_prelu_neg (α : ℝ) {x : ℝ} (hx : x < 0) :
    HasDerivAt (prelu α) α x := by
  have hmul : HasDerivAt (fun y : ℝ ↦ α * y) α x := by
    simpa using (hasDerivAt_id x).const_mul α
  refine hmul.congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds hx] with y hy
  simp [prelu, not_le_of_gt hy]

/-- Channelwise 2D Parametric ReLU applying `prelu (α c)` at every spatial position. -/
noncomputable def prelu2D {C H W : ℕ} (α : Fin C → ℝ) (x : Fin C → Fin H → Fin W → ℝ) :
    Fin C → Fin H → Fin W → ℝ :=
  fun c r col ↦ prelu (α c) (x c r col)

@[simp, grind =]
lemma prelu2D_apply {C H W : ℕ} (α : Fin C → ℝ) (x : Fin C → Fin H → Fin W → ℝ)
    (c : Fin C) (r : Fin H) (col : Fin W) :
    prelu2D α x c r col = prelu (α c) (x c r col) :=
  rfl

/-- `prelu2D α` is continuous on `Fin C → Fin H → Fin W → ℝ`. -/
theorem continuous_prelu2D {C H W : ℕ} (α : Fin C → ℝ) :
    Continuous (prelu2D (C := C) (H := H) (W := W) α) :=
  continuous_pi fun c ↦ continuous_pi fun r ↦ continuous_pi fun col ↦
    (continuous_prelu (α c)).comp
      ((continuous_apply col).comp ((continuous_apply r).comp (continuous_apply c)))

end Layers

/-! ### 3. Recursive Depth-`d` 2D U-Net Operator and Grid-Size Independence -/

section UNetArchitecture

/-- Architectural hyperparameters of the 2D U-Net preconditioner. -/
structure UNetHyperparameters where
  /-- Number of input channels. -/
  inCh : ℕ
  /-- Number of output channels. -/
  outCh : ℕ
  /-- Number of encoder/decoder downsampling stages. -/
  depth : ℕ
  /-- Feature channels per convolutional layer. -/
  channelsPerLayer : ℕ
  /-- Feature channels per residual/recurrent state. -/
  channelsPerState : ℕ
  /-- Convolutional kernel size. -/
  kSize : ℕ
  /-- Downsampling/upsampling stride. -/
  stride : ℕ
  /-- Spatial zero-padding width. -/
  padding : ℕ
  /-- Whether batch normalization is enabled. -/
  useBatchNorm : Bool
  /-- Whether convolutional biases are enabled. -/
  useBias : Bool

/-- Architectural hyperparameter configuration for the Helmholtz U-Net preconditioner. -/
def tableModelHyperparameters : UNetHyperparameters where
  inCh := 5
  outCh := 2
  depth := 4
  channelsPerLayer := 32
  channelsPerState := 32
  kSize := 8
  stride := 2
  padding := 3
  useBatchNorm := true
  useBias := true

/-- Training schedule hyperparameters for operator preconditioning. -/
structure TrainingHyperparameters where
  /-- Maximum number of training epochs. -/
  maxEpoch : ℕ
  /-- Mini-batch size. -/
  batchSize : ℕ
  /-- Pseudo-random generator seed. -/
  seed : ℕ
  /-- Gradient norm clipping threshold. -/
  gradClip : ℝ
  /-- Initial Adam learning rate. -/
  initialLR : ℝ
  /-- Minimum Adam learning rate. -/
  minLR : ℝ

/-- Adam training hyperparameter values for the Helmholtz U-Net preconditioner. -/
noncomputable def tableTrainingHyperparameters : TrainingHyperparameters where
  maxEpoch := 500
  batchSize := 32
  seed := 42
  gradClip := 1
  initialLR := 1e-3
  minLR := 1e-5

/-- Under `tableModelHyperparameters` (`kSize = 8`, `stride = 2`, `padding = 3`), `Conv2D` halves
`2 * h` to `h` and `ConvT2D` doubles `h` back to `2 * h` for all `h ≥ 1`. -/
lemma tableModelHyperparameters_matches_halving :
    ∀ h : ℕ, 1 ≤ h →
      conv2DOutDim (2 * h) tableModelHyperparameters.kSize
        tableModelHyperparameters.stride tableModelHyperparameters.padding = h ∧
      convT2DOutDim h tableModelHyperparameters.kSize
        tableModelHyperparameters.stride tableModelHyperparameters.padding = 2 * h := by
  intro h hh
  exact ⟨conv2DOutDim_eight_two_three hh, convT2DOutDim_eight_two_three hh⟩

/-- Positivity and ordering `0 < minLR < initialLR` of `tableTrainingHyperparameters`. -/
lemma tableTrainingHyperparameters_pos :
    0 < tableTrainingHyperparameters.maxEpoch ∧
    0 < tableTrainingHyperparameters.batchSize ∧
    0 < tableTrainingHyperparameters.gradClip ∧
    0 < tableTrainingHyperparameters.minLR ∧
    tableTrainingHyperparameters.minLR < tableTrainingHyperparameters.initialLR := by
  dsimp [tableTrainingHyperparameters]
  norm_num

/-- Concatenate two `ch`-channel 2D feature maps along the channel dimension (`2 * ch`). -/
def concatSameChannels2D {ch H W : ℕ}
    (x y : Fin ch → Fin H → Fin W → ℝ) : Fin (2 * ch) → Fin H → Fin W → ℝ :=
  fun c r col ↦
    if h : c.1 < ch then x ⟨c.1, h⟩ r col
    else y ⟨c.1 - ch, by have hc := c.2; omega⟩ r col

@[simp, grind =]
lemma concatSameChannels2D_apply_left {ch H W : ℕ}
    (x y : Fin ch → Fin H → Fin W → ℝ) {c : Fin (2 * ch)} (hc : c.1 < ch)
    (r : Fin H) (col : Fin W) :
    concatSameChannels2D x y c r col = x ⟨c.1, hc⟩ r col := by
  simp [concatSameChannels2D, hc]

@[simp, grind =]
lemma concatSameChannels2D_apply_right {ch H W : ℕ}
    (x y : Fin ch → Fin H → Fin W → ℝ) {c : Fin (2 * ch)} (hc : ch ≤ c.1)
    (r : Fin H) (col : Fin W) :
    concatSameChannels2D x y c r col =
      y ⟨c.1 - ch, Nat.sub_lt_left_of_lt_add hc (by rw [← Nat.two_mul]; exact c.2)⟩ r col := by
  simp [concatSameChannels2D, Nat.not_lt.mpr hc]

/-- Channel concatenation `concatSameChannels2D` is jointly continuous in both tensors. -/
theorem continuous_concatSameChannels2D {ch H W : ℕ} :
    Continuous (fun p : (Fin ch → Fin H → Fin W → ℝ) × (Fin ch → Fin H → Fin W → ℝ) ↦
      concatSameChannels2D p.1 p.2) := by
  refine continuous_pi fun c ↦ continuous_pi fun r ↦ continuous_pi fun col ↦ ?_
  have h_apply : ∀ i : Fin ch, Continuous fun x : Fin ch → Fin H → Fin W → ℝ ↦ x i r col :=
    fun i ↦ (continuous_apply col).comp ((continuous_apply r).comp (continuous_apply i))
  dsimp only [concatSameChannels2D]
  split_ifs with h
  · exact (h_apply ⟨c.1, h⟩).comp continuous_fst
  · exact (h_apply ⟨c.1 - ch, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h)
      (by rw [← Nat.two_mul]; exact c.2)⟩).comp continuous_snd

/-- Spatial crop or zero-padding alignment of a 2D multichannel tensor to target extent
`H' × W'`. When `(H', W') = (H, W)` this is identically the `Fin.cast` transport of `x`. -/
def resizeTensor2D {C H W : ℕ} (H' W' : ℕ) (x : Fin C → Fin H → Fin W → ℝ) :
    Fin C → Fin H' → Fin W' → ℝ :=
  fun c r col ↦
    if hr : r.1 < H then
      if hc : col.1 < W then x c ⟨r.1, hr⟩ ⟨col.1, hc⟩ else 0
    else 0

@[simp, grind =]
theorem resizeTensor2D_self {C H W : ℕ} (x : Fin C → Fin H → Fin W → ℝ) :
    resizeTensor2D H W x = x := by
  ext c r col
  simp [resizeTensor2D, r.2, col.2]

/-- When target extents equal source extents, `resizeTensor2D` reduces to `Fin.cast`. -/
theorem resizeTensor2D_eq_cast {C H W H' W' : ℕ} (hH : H' = H) (hW : W' = W)
    (x : Fin C → Fin H → Fin W → ℝ) (c : Fin C) (r : Fin H') (col : Fin W') :
    resizeTensor2D H' W' x c r col = x c (r.cast hH) (col.cast hW) := by
  subst hH hW
  simp [resizeTensor2D, r.2, col.2]

/-- Spatial resizing `resizeTensor2D H' W'` is continuous in `x`. -/
theorem continuous_resizeTensor2D {C H W : ℕ} (H' W' : ℕ) :
    Continuous (resizeTensor2D (C := C) (H := H) (W := W) H' W') := by
  refine continuous_pi fun c ↦ continuous_pi fun r ↦ continuous_pi fun col ↦ ?_
  dsimp only [resizeTensor2D]
  split_ifs
  · exact (continuous_apply _).comp ((continuous_apply _).comp (continuous_apply c))
  · exact continuous_const
  · exact continuous_const

/-- Recursive depth-`d` U-Net core with `ch` internal channels and encoder/decoder kernel size
`kSize`: a `3 × 3` bottleneck at `depth = 0`, and at `depth = d + 1` an encoder down-block
(`Conv2D + BN + PReLU`), recursive subnetwork, decoder up-block (`ConvT2D + BN + PReLU`),
skip concatenation, and `1 × 1` skip-fusion block (`Conv2D + BN + PReLU`). -/
inductive UNetCore (ch kSize : ℕ) : ℕ → Type
  | bottleneck
      (conv : Conv2DLayer ch ch 3)
      (bn : BatchNorm2D ch)
      (alpha : Fin ch → ℝ) : UNetCore ch kSize 0
  | stage {d : ℕ}
      (down : Conv2DLayer ch ch kSize)
      (bnDown : BatchNorm2D ch)
      (alphaDown : Fin ch → ℝ)
      (inner : UNetCore ch kSize d)
      (up : ConvT2DLayer ch ch kSize)
      (bnUp : BatchNorm2D ch)
      (alphaUp : Fin ch → ℝ)
      (fuse : Conv2DLayer (2 * ch) ch 1)
      (bnFuse : BatchNorm2D ch)
      (alphaFuse : Fin ch → ℝ) : UNetCore ch kSize (d + 1)

/-- Output spatial extent of `UNetCore` at depth `d` on input extent `H`. -/
def unetCoreOutDim (kSize stride padding : ℕ) : ℕ → ℕ → ℕ
  | 0, H => conv2DOutDim H 3 1 1
  | d + 1, H =>
      conv2DOutDim
        (convT2DOutDim
          (unetCoreOutDim kSize stride padding d (conv2DOutDim H kSize stride padding))
          kSize stride padding)
        1 1 0

/-- Exact preservation of `2^d * h` spatial dimensions by `UNetCore` under `(8, 2, 3)`. -/
theorem unetCoreOutDim_eight_two_three_pow_two :
    ∀ (d h : ℕ), 1 ≤ h → unetCoreOutDim 8 2 3 d (2 ^ d * h) = 2 ^ d * h
  | 0, h, hh => by
    simpa [unetCoreOutDim] using conv2DOutDim_three_one_one hh
  | d + 1, h, hh => by
    have hpow : 2 ^ (d + 1) * h = 2 * (2 ^ d * h) := by ring
    have hge : 1 ≤ 2 ^ d * h := Nat.mul_pos (Nat.pow_pos (by decide)) hh
    rw [hpow, unetCoreOutDim]
    rw [conv2DOutDim_eight_two_three hge]
    rw [unetCoreOutDim_eight_two_three_pow_two d h hh]
    rw [convT2DOutDim_eight_two_three hge]
    exact conv2DOutDim_one_one_zero (by omega)

namespace UNetCore

/-- Trainable parameter count of a depth-`d` `UNetCore`. -/
def paramCount {ch kSize : ℕ} : {d : ℕ} → UNetCore ch kSize d → ℕ
  | 0, .bottleneck conv bn _ => conv.paramCount + bn.paramCount + ch
  | _ + 1, .stage down bnDown _ inner up bnUp _ fuse bnFuse _ =>
      down.paramCount + bnDown.paramCount + ch +
      inner.paramCount +
      up.paramCount + bnUp.paramCount + ch +
      fuse.paramCount + bnFuse.paramCount + ch

/-- Closed-form parameter count of `UNetCore ch kSize d`, depending strictly on `(ch, kSize, d)`. -/
theorem paramCount_eq {ch kSize : ℕ} :
    ∀ {d : ℕ} (c : UNetCore ch kSize d),
      c.paramCount =
        (ch * (ch * 9 + 1) + 2 * ch + ch) +
        d * ((ch * (ch * kSize * kSize + 1) + 2 * ch + ch) +
             (ch * ch * kSize * kSize + ch + 2 * ch + ch) +
             (ch * (2 * ch + 1) + 2 * ch + ch))
  | 0, .bottleneck conv bn _ => by
    simp only [paramCount, Conv2DLayer.paramCount_eq, BatchNorm2D.paramCount_eq]
    ring
  | d + 1, .stage down bnDown _ inner up bnUp _ fuse bnFuse _ => by
    have ih := paramCount_eq inner
    simp only [paramCount, Conv2DLayer.paramCount_eq, ConvT2DLayer.paramCount_eq,
      BatchNorm2D.paramCount_eq, ih]
    ring

/-- Forward evaluation of a recursive depth-`d` `UNetCore`. -/
noncomputable def eval {ch kSize : ℕ} (stride padding : ℕ) :
    {d : ℕ} → UNetCore ch kSize d → {H W : ℕ} →
    (Fin ch → Fin H → Fin W → ℝ) →
    Fin ch → Fin (unetCoreOutDim kSize stride padding d H) →
      Fin (unetCoreOutDim kSize stride padding d W) → ℝ
  | 0, .bottleneck conv bn alpha, _, _, x =>
      prelu2D alpha (bn.eval (conv.eval 1 1 x))
  | _ + 1, .stage down bnDown alphaDown inner up bnUp alphaUp fuse bnFuse alphaFuse,
      _, _, x =>
      let downAct := prelu2D alphaDown (bnDown.eval (down.eval stride padding x))
      let innerOut := inner.eval stride padding downAct
      let upOut := prelu2D alphaUp (bnUp.eval (up.eval stride padding innerOut))
      let skip := resizeTensor2D _ _ x
      let fused := concatSameChannels2D skip upOut
      prelu2D alphaFuse (bnFuse.eval (fuse.eval 1 0 fused))

/-- Every `UNetCore.eval` is continuous in the input feature tensor `x`. -/
theorem continuous_eval {ch kSize stride padding : ℕ} :
    ∀ {d : ℕ} (core : UNetCore ch kSize d) {H W : ℕ},
      Continuous (core.eval stride padding (H := H) (W := W))
  | 0, .bottleneck conv bn alpha, H, W =>
      (continuous_prelu2D alpha).comp
        (bn.continuous_eval.comp (conv.continuous_eval (stride := 1) (padding := 1)))
  | d + 1, .stage down bnDown alphaDown inner up bnUp alphaUp fuse bnFuse alphaFuse, H, W => by
      have hdown : Continuous fun x : Fin ch → Fin H → Fin W → ℝ ↦
          prelu2D alphaDown (bnDown.eval (down.eval stride padding x)) :=
        (continuous_prelu2D alphaDown).comp
          (bnDown.continuous_eval.comp
            (down.continuous_eval (stride := stride) (padding := padding)))
      have hinner := (inner.continuous_eval (stride := stride) (padding := padding)).comp hdown
      have hup : Continuous fun x : Fin ch → Fin H → Fin W → ℝ ↦
          prelu2D alphaUp (bnUp.eval (up.eval stride padding
            (inner.eval stride padding
              (prelu2D alphaDown (bnDown.eval (down.eval stride padding x)))))) :=
        ((continuous_prelu2D alphaUp).comp
          (bnUp.continuous_eval.comp
            (up.continuous_eval (stride := stride) (padding := padding)))).comp hinner
      have hskip : Continuous fun x : Fin ch → Fin H → Fin W → ℝ ↦
          resizeTensor2D
            (convT2DOutDim
              (unetCoreOutDim kSize stride padding d (conv2DOutDim H kSize stride padding))
              kSize stride padding)
            (convT2DOutDim
              (unetCoreOutDim kSize stride padding d (conv2DOutDim W kSize stride padding))
              kSize stride padding) x :=
        continuous_resizeTensor2D _ _
      have hcat := continuous_concatSameChannels2D.comp (hskip.prodMk hup)
      exact ((continuous_prelu2D alphaFuse).comp
        (bnFuse.continuous_eval.comp (fuse.continuous_eval (stride := 1) (padding := 0)))).comp hcat

/-- On dyadic spatial grids `(2^(d+1) * h) × (2^(d+1) * w)` with `(kSize, stride, padding) =
(8, 2, 3)`, the skip tensor entering `fuse` matches the encoder input `x` without any
padding or cropping. -/
theorem stage_skip_exact {ch d h w : ℕ} (hh : 1 ≤ h) (hw : 1 ≤ w)
    (x : Fin ch → Fin (2 ^ (d + 1) * h) → Fin (2 ^ (d + 1) * w) → ℝ) :
    let hUp := convT2DOutDim
      (unetCoreOutDim 8 2 3 d (conv2DOutDim (2 ^ (d + 1) * h) 8 2 3)) 8 2 3
    let wUp := convT2DOutDim
      (unetCoreOutDim 8 2 3 d (conv2DOutDim (2 ^ (d + 1) * w) 8 2 3)) 8 2 3
    hUp = 2 ^ (d + 1) * h ∧ wUp = 2 ^ (d + 1) * w ∧
      ∀ c r col,
        resizeTensor2D hUp wUp x c r col =
          x c (r.cast (by
            have hpow : 2 ^ (d + 1) * h = 2 * (2 ^ d * h) := by ring
            have hge : 1 ≤ 2 ^ d * h := Nat.mul_pos (Nat.pow_pos (by decide)) hh
            dsimp only [hUp]
            rw [hpow, conv2DOutDim_eight_two_three hge,
              unetCoreOutDim_eight_two_three_pow_two d h hh,
              convT2DOutDim_eight_two_three hge]))
          (col.cast (by
            have hpow : 2 ^ (d + 1) * w = 2 * (2 ^ d * w) := by ring
            have hge : 1 ≤ 2 ^ d * w := Nat.mul_pos (Nat.pow_pos (by decide)) hw
            dsimp only [wUp]
            rw [hpow, conv2DOutDim_eight_two_three hge,
              unetCoreOutDim_eight_two_three_pow_two d w hw,
              convT2DOutDim_eight_two_three hge])) := by
  have hpowH : 2 ^ (d + 1) * h = 2 * (2 ^ d * h) := by ring
  have hpowW : 2 ^ (d + 1) * w = 2 * (2 ^ d * w) := by ring
  have hgeH : 1 ≤ 2 ^ d * h := Nat.mul_pos (Nat.pow_pos (by decide)) hh
  have hgeW : 1 ≤ 2 ^ d * w := Nat.mul_pos (Nat.pow_pos (by decide)) hw
  have hH : convT2DOutDim
      (unetCoreOutDim 8 2 3 d (conv2DOutDim (2 ^ (d + 1) * h) 8 2 3)) 8 2 3 =
      2 ^ (d + 1) * h := by
    rw [hpowH, conv2DOutDim_eight_two_three hgeH,
      unetCoreOutDim_eight_two_three_pow_two d h hh, convT2DOutDim_eight_two_three hgeH]
  have hW : convT2DOutDim
      (unetCoreOutDim 8 2 3 d (conv2DOutDim (2 ^ (d + 1) * w) 8 2 3)) 8 2 3 =
      2 ^ (d + 1) * w := by
    rw [hpowW, conv2DOutDim_eight_two_three hgeW,
      unetCoreOutDim_eight_two_three_pow_two d w hw, convT2DOutDim_eight_two_three hgeW]
  refine ⟨hH, hW, fun c r col ↦ ?_⟩
  exact resizeTensor2D_eq_cast hH hW x c r col

end UNetCore

/-- Full 2D U-Net neural network with `inCh` input channels, `outCh` output channels, `hiddenCh`
latent channels, down/upsampling kernel size `kSize`, and recursion `depth`. -/
structure UNet2D (inCh outCh hiddenCh kSize depth : ℕ) where
  /-- Stride used by encoder/decoder downsampling and upsampling layers. -/
  stride : ℕ
  /-- Padding used by encoder/decoder downsampling and upsampling layers. -/
  padding : ℕ
  /-- Initial `3 × 3` input projection convolution. -/
  inProj : Conv2DLayer inCh hiddenCh 3
  /-- Batch normalization following `inProj`. -/
  inBN : BatchNorm2D hiddenCh
  /-- PReLU slopes following `inBN`. -/
  inAlpha : Fin hiddenCh → ℝ
  /-- Recursive depth-`depth` U-Net encoder–bottleneck–decoder core. -/
  core : UNetCore hiddenCh kSize depth
  /-- Final `1 × 1` output projection convolution. -/
  outProj : Conv2DLayer hiddenCh outCh 1

/-- Output spatial extent of `UNet2D` on input extent `H`. -/
def unet2DOutDim (kSize stride padding depth H : ℕ) : ℕ :=
  conv2DOutDim (unetCoreOutDim kSize stride padding depth (conv2DOutDim H 3 1 1)) 1 1 0

/-- Exact spatial dimension preservation of `UNet2D` on `(2^depth * h) × (2^depth * w)` grids
for every `1 ≤ h, w` when `(kSize, stride, padding) = (8, 2, 3)`. -/
theorem unet2DOutDim_eight_two_three_pow_two (depth h : ℕ) (hh : 1 ≤ h) :
    unet2DOutDim 8 2 3 depth (2 ^ depth * h) = 2 ^ depth * h := by
  have hge : 1 ≤ 2 ^ depth * h := Nat.mul_pos (Nat.pow_pos (by decide)) hh
  rw [unet2DOutDim, conv2DOutDim_three_one_one hge,
    unetCoreOutDim_eight_two_three_pow_two depth h hh, conv2DOutDim_one_one_zero hge]

namespace UNet2D

/-- Total trainable parameter count of `UNet2D`. -/
def paramCount {inCh outCh hiddenCh kSize depth : ℕ}
    (u : UNet2D inCh outCh hiddenCh kSize depth) : ℕ :=
  u.inProj.paramCount + u.inBN.paramCount + hiddenCh + u.core.paramCount + u.outProj.paramCount

/-- Exact parameter-count formula independent of any spatial grid size `N`. -/
theorem paramCount_eq {inCh outCh hiddenCh kSize depth : ℕ}
    (u : UNet2D inCh outCh hiddenCh kSize depth) :
    u.paramCount =
      (hiddenCh * (inCh * 9 + 1) + 2 * hiddenCh + hiddenCh) +
      ((hiddenCh * (hiddenCh * 9 + 1) + 2 * hiddenCh + hiddenCh) +
       depth * ((hiddenCh * (hiddenCh * kSize * kSize + 1) + 2 * hiddenCh + hiddenCh) +
                (hiddenCh * hiddenCh * kSize * kSize + hiddenCh + 2 * hiddenCh + hiddenCh) +
                (hiddenCh * (2 * hiddenCh + 1) + 2 * hiddenCh + hiddenCh))) +
      outCh * (hiddenCh + 1) := by
  simp only [paramCount, Conv2DLayer.paramCount_eq, BatchNorm2D.paramCount_eq,
    UNetCore.paramCount_eq]
  ring

/-- Raw forward pass of `UNet2D` on an `(H, W)` tensor. -/
noncomputable def eval {inCh outCh hiddenCh kSize depth : ℕ}
    (u : UNet2D inCh outCh hiddenCh kSize depth) {H W : ℕ}
    (x : Fin inCh → Fin H → Fin W → ℝ) :
    Fin outCh → Fin (unet2DOutDim kSize u.stride u.padding depth H) →
      Fin (unet2DOutDim kSize u.stride u.padding depth W) → ℝ :=
  let h0 := prelu2D u.inAlpha (u.inBN.eval (u.inProj.eval 1 1 x))
  let hCore := u.core.eval u.stride u.padding h0
  u.outProj.eval 1 0 hCore

/-- `UNet2D.eval` is continuous in the input tensor `x`. -/
theorem continuous_eval {inCh outCh hiddenCh kSize depth H W : ℕ}
    (u : UNet2D inCh outCh hiddenCh kSize depth) :
    Continuous (u.eval (H := H) (W := W)) := by
  have h0 : Continuous fun x : Fin inCh → Fin H → Fin W → ℝ ↦
      prelu2D u.inAlpha (u.inBN.eval (u.inProj.eval 1 1 x)) :=
    (continuous_prelu2D u.inAlpha).comp
      (u.inBN.continuous_eval.comp (u.inProj.continuous_eval (stride := 1) (padding := 1)))
  have hcore := (u.core.continuous_eval (stride := u.stride) (padding := u.padding)).comp h0
  exact (u.outProj.continuous_eval (stride := 1) (padding := 0)).comp hcore

/-- Grid-aligned evaluation of `UNet2D` on `N × N` tensors (coinciding with pure `Fin.cast`
transport of `u.eval` whenever `unet2DOutDim kSize u.stride u.padding depth N = N`). -/
noncomputable def evalGrid {inCh outCh hiddenCh kSize depth : ℕ}
    (u : UNet2D inCh outCh hiddenCh kSize depth) (N : ℕ)
    (x : Fin inCh → Fin N → Fin N → ℝ) : Fin outCh → Fin N → Fin N → ℝ :=
  resizeTensor2D N N (u.eval x)

/-- Whenever `unet2DOutDim` preserves `N`, `evalGrid N` coincides with `u.eval` up to `Fin.cast`. -/
theorem evalGrid_eq_cast_of_outDim_eq {inCh outCh hiddenCh kSize depth N : ℕ}
    (u : UNet2D inCh outCh hiddenCh kSize depth)
    (hN : unet2DOutDim kSize u.stride u.padding depth N = N)
    (x : Fin inCh → Fin N → Fin N → ℝ) (oc : Fin outCh) (r col : Fin N) :
    u.evalGrid N x oc r col = u.eval x oc (r.cast hN.symm) (col.cast hN.symm) :=
  resizeTensor2D_eq_cast hN.symm hN.symm (u.eval x) oc r col

/-- Continuity of `UNet2D.evalGrid` for every spatial size `N`. -/
theorem continuous_evalGrid {inCh outCh hiddenCh kSize depth : ℕ}
    (u : UNet2D inCh outCh hiddenCh kSize depth) (N : ℕ) :
    Continuous (u.evalGrid N) :=
  (continuous_resizeTensor2D N N).comp u.continuous_eval

end UNet2D

/-- Coefficient input space `𝒫 = ℂ^n × ℝ^n × ℂ^n` of source, velocity, and PML/damping fields
`(b, c, σ)`. -/
abbrev OperatorInput (n : ℕ) :=
  (Fin n → ℂ) × (Fin n → ℝ) × (Fin n → ℂ)

namespace UNet2D

/-- Nonlinear neural operator preconditioner `𝒩(b, c, σ) : ℂ^{N²}`. -/
noncomputable def precondOp {hiddenCh kSize depth : ℕ}
    (u : UNet2D 5 2 hiddenCh kSize depth) (N : ℕ)
    (b : Fin (N * N) → ℂ) (c : Fin (N * N) → ℝ) (σ : Fin (N * N) → ℂ) :
    Fin (N * N) → ℂ :=
  unpackUNetOutput N (u.evalGrid N (packUNetInput N (b, c, σ)))

/-- Operator form `𝒩 : 𝒫 → 𝒰` mapping `(b, c, σ) ↦ 𝒩(b, c, σ)`. -/
noncomputable def precondOperator {hiddenCh kSize depth : ℕ}
    (u : UNet2D 5 2 hiddenCh kSize depth) (N : ℕ) :
    OperatorInput (N * N) → (Fin (N * N) → ℂ) :=
  fun p ↦ u.precondOp N p.1 p.2.1 p.2.2

/-- Curried preconditioner `𝒩(c, σ) : ℂ^{N²} → ℂ^{N²}` satisfying
`𝒩(b, c, σ) = 𝒩(c, σ)(b)`. -/
noncomputable def precondCurried {hiddenCh kSize depth : ℕ}
    (u : UNet2D 5 2 hiddenCh kSize depth) (N : ℕ)
    (c : Fin (N * N) → ℝ) (σ : Fin (N * N) → ℂ) :
    (Fin (N * N) → ℂ) → (Fin (N * N) → ℂ) :=
  fun b ↦ u.precondOp N b c σ

/-- Definitional currying identity `u.precondOp N b c σ = u.precondCurried N c σ b`. -/
theorem precondOp_eq_curried {hiddenCh kSize depth : ℕ}
    (u : UNet2D 5 2 hiddenCh kSize depth) (N : ℕ)
    (b : Fin (N * N) → ℂ) (c : Fin (N * N) → ℝ) (σ : Fin (N * N) → ℂ) :
    u.precondOp N b c σ = u.precondCurried N c σ b :=
  rfl

/-- The neural operator preconditioner is continuous in `(b, c, σ)` for every grid size `N`. -/
theorem continuous_precondOp {hiddenCh kSize depth : ℕ}
    (u : UNet2D 5 2 hiddenCh kSize depth) (N : ℕ) :
    Continuous (u.precondOperator N) :=
  (continuous_unpackUNetOutput N).comp ((u.continuous_evalGrid N).comp (continuous_packUNetInput N))

/-- Grid-size independence of trainable parameter count: a single parameter count `p` given by the
closed-form `(5, 2, hiddenCh, kSize, depth)` polynomial (independent of `N`) governs `u` across
every spatial grid size `N`, with `u.precondOperator N` continuous for all `N` and exact spatial
dimension preservation on dyadic grids `2 ^ depth * h` (`1 ≤ h`) when `(kSize, stride, padding) =
(8, 2, 3)`. -/
theorem paramCount_independent_of_gridSize {hiddenCh kSize depth : ℕ}
    (u : UNet2D 5 2 hiddenCh kSize depth) :
    ∃ p : ℕ,
      p =
        (hiddenCh * (5 * 9 + 1) + 2 * hiddenCh + hiddenCh) +
        ((hiddenCh * (hiddenCh * 9 + 1) + 2 * hiddenCh + hiddenCh) +
         depth * ((hiddenCh * (hiddenCh * kSize * kSize + 1) + 2 * hiddenCh + hiddenCh) +
                  (hiddenCh * hiddenCh * kSize * kSize + hiddenCh + 2 * hiddenCh + hiddenCh) +
                  (hiddenCh * (2 * hiddenCh + 1) + 2 * hiddenCh + hiddenCh))) +
        2 * (hiddenCh + 1) ∧
      u.paramCount = p ∧
      (∀ N : ℕ, Continuous (u.precondOperator N)) ∧
      (kSize = 8 → u.stride = 2 → u.padding = 3 → ∀ h : ℕ, 1 ≤ h →
        ∃ hN : unet2DOutDim kSize u.stride u.padding depth (2 ^ depth * h) = 2 ^ depth * h,
          ∀ (x : Fin 5 → Fin (2 ^ depth * h) → Fin (2 ^ depth * h) → ℝ) oc r col,
            u.evalGrid (2 ^ depth * h) x oc r col =
              u.eval x oc (r.cast hN.symm) (col.cast hN.symm)) := by
  refine ⟨u.paramCount, u.paramCount_eq, rfl, fun N ↦ u.continuous_precondOp N, ?_⟩
  intro hk hs hp h hh
  have hN : unet2DOutDim kSize u.stride u.padding depth (2 ^ depth * h) = 2 ^ depth * h := by
    subst hk
    rw [hs, hp]
    exact unet2DOutDim_eight_two_three_pow_two depth h hh
  exact ⟨hN, fun x oc r col ↦ u.evalGrid_eq_cast_of_outDim_eq hN x oc r col⟩

/-- Physics-informed squared relative residual `‖b - A û‖² / ‖b‖²` for a discrete Helmholtz
matrix `A`. -/
noncomputable def relativeResidualSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b uHat : Fin n → ℂ) : ℝ :=
  (∑ i : Fin n, ‖b i - Matrix.mulVec A uHat i‖ ^ 2) / (∑ i : Fin n, ‖b i‖ ^ 2)

/-- Exact inverse-approximation characterization: if `b ≠ 0`, zero relative residual implies
`A *ᵥ (u.precondOp N b c σ) = b`, hence equality with `A⁻¹ *ᵥ b` whenever `A` is invertible. -/
theorem precondOp_eq_inv_mulVec_of_relativeResidualSq_eq_zero {hiddenCh kSize depth N : ℕ}
    (u : UNet2D 5 2 hiddenCh kSize depth) (A : Matrix (Fin (N * N)) (Fin (N * N)) ℂ)
    {b : Fin (N * N) → ℂ} (hb : b ≠ 0) (c : Fin (N * N) → ℝ) (σ : Fin (N * N) → ℂ)
    (hres : relativeResidualSq A b (u.precondOp N b c σ) = 0)
    (hA : IsUnit A.det) :
    u.precondOp N b c σ = Matrix.mulVec A⁻¹ b := by
  have hb_pos : 0 < ∑ i : Fin (N * N), ‖b i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hb
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ ‖b i‖ ^ 2 := fun i _ ↦ sq_nonneg _
    have hterm : 0 < ‖b i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))
  have hnum : ∑ i : Fin (N * N), ‖b i - Matrix.mulVec A (u.precondOp N b c σ) i‖ ^ 2 = 0 := by
    unfold relativeResidualSq at hres
    exact (div_eq_zero_iff.mp hres).resolve_right hb_pos.ne'
  have hterm0 : ∀ i : Fin (N * N),
      ‖b i - Matrix.mulVec A (u.precondOp N b c σ) i‖ ^ 2 = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at hnum
    exact fun i ↦ hnum i (Finset.mem_univ i)
  have hmul : Matrix.mulVec A (u.precondOp N b c σ) = b := by
    funext i
    have hi : b i - Matrix.mulVec A (u.precondOp N b c σ) i = 0 := by
      have hsq := hterm0 i
      rw [sq_eq_zero_iff, norm_eq_zero] at hsq
      exact hsq
    exact (sub_eq_zero.mp hi).symm
  calc
    u.precondOp N b c σ = Matrix.mulVec (A⁻¹ * A) (u.precondOp N b c σ) := by
      rw [Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
    _ = Matrix.mulVec A⁻¹ (Matrix.mulVec A (u.precondOp N b c σ)) := by
      rw [Matrix.mulVec_mulVec]
    _ = Matrix.mulVec A⁻¹ b := by
      rw [hmul]

end UNet2D

end UNetArchitecture

end Papers.arxiv_2607_16906

end

public section

namespace Papers.arxiv_2607_16906

/-! #### Non-Vacuity Witness for Table `tab:model_hyperparameters` -/

private noncomputable def stdBN2D (C : ℕ) : BatchNorm2D C where
  gamma := fun _ ↦ 1
  beta := fun _ ↦ 0
  runningMean := fun _ ↦ 0
  runningVar := fun _ ↦ 1
  eps := 1e-5

private def uniformConv2D (inCh outCh kSize : ℕ) (w b : ℝ) : Conv2DLayer inCh outCh kSize where
  kernel := fun _ _ _ _ ↦ w
  bias := fun _ ↦ b

private def uniformConvT2D (inCh outCh kSize : ℕ) (w b : ℝ) : ConvT2DLayer inCh outCh kSize where
  kernel := fun _ _ _ _ ↦ w
  bias := fun _ ↦ b

private noncomputable def mkUniformCore (ch kSize : ℕ) : (d : ℕ) → UNetCore ch kSize d
  | 0 => .bottleneck (uniformConv2D ch ch 3 (1 / 100) 0) (stdBN2D ch) (fun _ ↦ 1 / 4)
  | d + 1 =>
      .stage
        (uniformConv2D ch ch kSize (1 / 100) 0) (stdBN2D ch) (fun _ ↦ 1 / 4)
        (mkUniformCore ch kSize d)
        (uniformConvT2D ch ch kSize (1 / 100) 0) (stdBN2D ch) (fun _ ↦ 1 / 4)
        (uniformConv2D (2 * ch) ch 1 (1 / 100) 0) (stdBN2D ch) (fun _ ↦ 1 / 4)

/-- Concrete non-vacuous `UNet2D` instance configured with `inCh = 5`, `outCh = 2`,
`hiddenCh = 32`, `kSize = 8`, `stride = 2`, `padding = 3`, `depth = 4`, nontrivial nonzero
convolutional weights, unit-scale batch normalization, and PReLU slope `1/4`. -/
noncomputable def tableExampleUNet : UNet2D 5 2 32 8 4 where
  stride := 2
  padding := 3
  inProj := uniformConv2D 5 32 3 (1 / 100) (1 / 10)
  inBN := stdBN2D 32
  inAlpha := fun _ ↦ 1 / 4
  core := mkUniformCore 32 8 4
  outProj := uniformConv2D 32 2 1 (1 / 100) 0

/-- Concrete non-vacuity verification: `tableExampleUNet` has strictly nonzero parameters
(`paramCount = 544994`), preserves both the `64 × 64` training grid (`64 = 2^4 * 4`) and the
`512 × 512` head-CT test grid (`512 = 2^4 * 32`), and yields continuous nonlinear preconditioners
on both grids with identical parameter count. -/
theorem tableExampleUNet_witness :
    tableExampleUNet.stride = 2 ∧
    tableExampleUNet.padding = 3 ∧
    tableExampleUNet.inProj.kernel 0 0 0 0 ≠ 0 ∧
    tableExampleUNet.paramCount = 544994 ∧
    unet2DOutDim 8 tableExampleUNet.stride tableExampleUNet.padding 4 64 = 64 ∧
    unet2DOutDim 8 tableExampleUNet.stride tableExampleUNet.padding 4 512 = 512 ∧
    Continuous (tableExampleUNet.precondOperator 64) ∧
    Continuous (tableExampleUNet.precondOperator 512) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_,
    tableExampleUNet.continuous_precondOp 64, tableExampleUNet.continuous_precondOp 512⟩
  · dsimp [tableExampleUNet, uniformConv2D]
    norm_num
  · rw [UNet2D.paramCount_eq]
  · simpa [tableExampleUNet] using unet2DOutDim_eight_two_three_pow_two 4 4 (by decide)
  · simpa [tableExampleUNet] using unet2DOutDim_eight_two_three_pow_two 4 32 (by decide)

end Papers.arxiv_2607_16906

end
