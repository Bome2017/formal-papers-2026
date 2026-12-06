module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangpu Guo, Xiang-Gen Xia, "Moving Target
   SAR Imaging Using Planar Arrays And Multidimensional Chinese Remainder Theorem (MD-CRT)--Part
   II: Two Subarray Designs", arXiv:2606.14911 (v1), https://arxiv.org/abs/2606.14911v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14911.CommonScaling
public import Papers.arxiv_2606_14911.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison Between Planar Common-Scaling Design and Separated 1D Processing

This module formalizes Section IV-A of Guo and Xia (`arXiv:2606.14911v1`),
comparing the proposed common-scaling two-subarray planar SAR framework with a conventional
separated scheme combining one-dimensional CRT-based cross-range shift recovery and cross-track
interferometric height estimation under identical platform size and minimum antenna spacing
constraints.

## Main declarations

- `Papers.arxiv_2606_14911.oneDimSignal`, `Papers.arxiv_2606_14911.oneDimFreq`,
  `Papers.arxiv_2606_14911.oneDimScaling`, `Papers.arxiv_2606_14911.oneDimModulus`:
  one-dimensional non-uniform linear subarray signal, normalized frequency, scaling factor
  $\beta_i^{(1\mathrm{D})}$, and scalar CRT modulus $L_i$.
- `one_dim_no_common_scaling`: Proposition 1, proving that two one-dimensional subarrays with
  the same number of antenna elements satisfy $\beta_1^{(1\mathrm{D})} = \beta_2^{(1\mathrm{D})}$
  if and only if $d_1 = d_2$.
- `Papers.arxiv_2606_14911.planar_modulus_det_abs`,
  `Papers.arxiv_2606_14911.planar_common_scaling_equal_elements_abs`,
  `Papers.arxiv_2606_14911.planar_common_scaling_equal_elements`,
  `Papers.arxiv_2606_14911.planar_common_scaling_sign_flip_example`: proof that equal antenna
  counts $|\det(\mathbf{N}_1)| = |\det(\mathbf{N}_2)|$ and common scaling $\beta_1 = \beta_2$
  imply $|\alpha_1| = |\alpha_2|$ and $|\det(\mathbf{M}_1)| = |\det(\mathbf{M}_2)|$, and under
  the standing positivity convention $\alpha_1, \alpha_2 > 0$ imply $\alpha_1 = \alpha_2$ and
  $\det(\mathbf{M}_1) = \det(\mathbf{M}_2)$ while still permitting distinct matrix moduli
  $\mathbf{N}_1 \ne \mathbf{N}_2$.
- `Papers.arxiv_2606_14911.ex1M₁`, `Papers.arxiv_2606_14911.ex1M₂`,
  `Papers.arxiv_2606_14911.ex1N₁`, `Papers.arxiv_2606_14911.ex1N₂`,
  `Papers.arxiv_2606_14911.ex1Rf`, `Papers.arxiv_2606_14911.ex1Array₁`,
  `Papers.arxiv_2606_14911.ex1Array₂`, `Papers.arxiv_2606_14911.ex1_isLcrm`,
  `Papers.arxiv_2606_14911.ex1_mem_fpdIntSet_iff`,
  `Papers.arxiv_2606_14911.ex1_unambiguous_range_iff`,
  `Papers.arxiv_2606_14911.ex1_param_error_bounds`: Example 1
  on a $19 \times 19$ platform with 175 antennas and minimum spacing $1$.
- `Papers.arxiv_2606_14911.realLcm`, `Papers.arxiv_2606_14911.ex2HorizArray₁`,
  `Papers.arxiv_2606_14911.ex2HorizArray₂`, `Papers.arxiv_2606_14911.ex2VertArray`,
  `Papers.arxiv_2606_14911.ex2_unambiguous_shift_range`,
  `ex1_beats_ex2_shift_error_at_seven`: Example 2 (with real-valued LCM $\mathrm{LCM}(L_1, L_2)$)
  and the strict cross-range shift reconstruction error bound advantage at $N_{\mathrm{DFT}} = 7$.

## Source correspondence

- `part2.tex`: Section IV-A (`part2.tex:644–909`), including Proposition 1 (`part2.tex:684–689`),
  Example 1 (`part2.tex:779–856`), Example 2 (`part2.tex:858–888`), and Eq. (47)–(59).

## Formalization Notes

- `planar_common_scaling_equal_elements` makes explicit the paper's standing positivity
  convention $\alpha_1, \alpha_2 > 0$ (`part2.tex:169–174`, `711–736`); without positivity,
  `planar_common_scaling_equal_elements_abs` yields $|\alpha_1| = |\alpha_2|$ and
  $|\det(\mathbf{M}_1)| = |\det(\mathbf{M}_2)|$, and
  `planar_common_scaling_sign_flip_example` witnesses the sign-flip counterexample
  $\alpha_2 = -\alpha_1$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_14911

open Matrix

section OneDimSubarrayModel

/-- One-dimensional non-uniform linear subarray SAR signal
$S_i(m) = \exp(j 2\pi \frac{F_i}{M} m)$ at the shifted range-Doppler cell for
$m = 0, 1, \dots, M - 1$ (`part2.tex:661–665`, Eq. (47)). -/
@[nolint defsWithUnderscore]
noncomputable def oneDimSignal (F : ℝ) (M : ℕ) (m : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (F / (M : ℝ)) * (m : ℝ) : ℝ) : ℂ))

/-- Normalized frequency $F_i = \frac{M \Delta_x d_i}{R_0 \lambda} \Delta_{\mathrm{shift}}$ of
the $i$-th one-dimensional subarray with $M$ antenna elements and inter-element spacing $d_i$
(`part2.tex:667–672`, Eq. (48)). -/
@[nolint defsWithUnderscore]
noncomputable def oneDimFreq (R₀ lam : ℝ) (M : ℕ) (deltaX d deltaShift : ℝ) : ℝ :=
  ((M : ℝ) * deltaX * d / (R₀ * lam)) * deltaShift

/-- Scaling factor $\beta_i^{(1\mathrm{D})} = \frac{R_0 \lambda}{M \Delta_x d_i}$ relating
$\Delta_{\mathrm{shift}} = \beta_i^{(1\mathrm{D})} F_i$ in the one-dimensional subarray
formulation (`part2.tex:674–681`, Eq. (49)). -/
@[nolint defsWithUnderscore]
noncomputable def oneDimScaling (R₀ lam : ℝ) (M : ℕ) (deltaX d : ℝ) : ℝ :=
  (R₀ * lam) / ((M : ℝ) * deltaX * d)

/-- Scalar CRT modulus $L_i = \frac{R \lambda}{\Delta_x d_i}$ of the $i$-th one-dimensional
non-uniform linear subarray with inter-element spacing $d_i$
(`part2.tex:862–866`, Eq. (55)). -/
@[nolint defsWithUnderscore]
noncomputable def oneDimModulus (R lam deltaX d : ℝ) : ℝ :=
  (R * lam) / (deltaX * d)

theorem oneDimSignal_def (F : ℝ) (M m : ℕ) :
    oneDimSignal F M m =
      Complex.exp (Complex.I * ((2 * Real.pi * (F / (M : ℝ)) * (m : ℝ) : ℝ) : ℂ)) := by
  rfl

theorem oneDimFreq_def (R₀ lam : ℝ) (M : ℕ) (deltaX d deltaShift : ℝ) :
    oneDimFreq R₀ lam M deltaX d deltaShift =
      ((M : ℝ) * deltaX * d / (R₀ * lam)) * deltaShift := by
  rfl

theorem oneDimScaling_def (R₀ lam : ℝ) (M : ℕ) (deltaX d : ℝ) :
    oneDimScaling R₀ lam M deltaX d = (R₀ * lam) / ((M : ℝ) * deltaX * d) := by
  rfl

theorem oneDimModulus_def (R lam deltaX d : ℝ) :
    oneDimModulus R lam deltaX d = (R * lam) / (deltaX * d) := by
  rfl

/-- Consistency relation $\beta_i^{(1\mathrm{D})} F_i = \Delta_{\mathrm{shift}}$ from
Eq. (49) (`part2.tex:674–681`). -/
theorem oneDimScaling_mul_oneDimFreq {R₀ lam deltaX d deltaShift : ℝ} {M : ℕ}
    (hM : M ≠ 0) (hRlam : R₀ * lam ≠ 0) (hdx : deltaX ≠ 0) (hd : d ≠ 0) :
    oneDimScaling R₀ lam M deltaX d * oneDimFreq R₀ lam M deltaX d deltaShift = deltaShift := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  rw [oneDimScaling_def, oneDimFreq_def]
  field_simp
  exact mul_div_cancel_left₀ deltaShift hRlam

/-- Expanding $F_i$ inside `oneDimSignal` cancels the element count $M$. -/
theorem oneDimSignal_eq {R₀ lam deltaX d deltaShift : ℝ} {M m : ℕ} (hM : M ≠ 0) :
    oneDimSignal (oneDimFreq R₀ lam M deltaX d deltaShift) M m =
      Complex.exp (Complex.I *
        ((2 * Real.pi * (deltaX * d * deltaShift / (R₀ * lam)) * (m : ℝ) : ℝ) : ℂ)) := by
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  rw [oneDimSignal_def, oneDimFreq_def]
  congr 3
  field_simp

/-- **Proposition 1**: when two one-dimensional non-uniform
linear subarrays have the same nonzero number $M$ of antenna elements, they share the same scaling
factor $\beta_1^{(1\mathrm{D})} = \beta_2^{(1\mathrm{D})}$ if and only if their inter-element
spacings coincide ($d_1 = d_2$). -/
theorem one_dim_no_common_scaling {R₀ lam deltaX d₁ d₂ : ℝ} {M : ℕ}
    (hM : M ≠ 0) (hRlam : R₀ * lam ≠ 0) (hdx : deltaX ≠ 0) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    oneDimScaling R₀ lam M deltaX d₁ = oneDimScaling R₀ lam M deltaX d₂ ↔ d₁ = d₂ := by
  constructor
  · intro h
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
    rw [oneDimScaling_def, oneDimScaling_def] at h
    field_simp at h
    exact (mul_left_cancel₀ hRlam h).symm
  · rintro rfl
    rfl

end OneDimSubarrayModel

section PlanarEqualElementCommonScaling

private theorem det_adjugate_transpose_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Mᵀ.adjugate.det = M.det := by
  rw [Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.det_fin_two]
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private theorem det_smul_fin_two (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (c • A).det = c ^ 2 * A.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- Element count identity $|\det(\mathbf{N}_j)| = \alpha_j^2 |\det(\mathbf{M}_j)|$ for the
2D-DFT matrix modulus $\mathbf{N}_j = \alpha_j \mathrm{adj}(\mathbf{M}_j^\top)$
(Section IV-A, line 718). -/
theorem planar_modulus_det_abs (alpha : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    |(subarrayModulus alpha M).det| = alpha ^ 2 * |M.det| := by
  rw [subarrayModulus_def, det_smul_fin_two, det_adjugate_transpose_fin_two, abs_mul, abs_sq]

/-- Equal-element-count common-scaling magnitude characterization in 2D (`part2.tex:722–736`):
without sign assumptions on $\alpha_1, \alpha_2$, equal element counts
$|\det(\mathbf{N}_1)| = |\det(\mathbf{N}_2)|$ and common scaling $\beta_1 = \beta_2$ imply
$|\alpha_1| = |\alpha_2|$, $|\det(\mathbf{M}_1)| = |\det(\mathbf{M}_2)|$, and
$\alpha_1 \det(\mathbf{M}_1) = \alpha_2 \det(\mathbf{M}_2)$. -/
theorem planar_common_scaling_equal_elements_abs {alpha₁ alpha₂ R lam : ℝ}
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hα₁ : alpha₁ ≠ 0) (hα₂ : alpha₂ ≠ 0) (hM₁ : M₁.det ≠ 0) (hM₂ : M₂.det ≠ 0)
    (hRlam : R * lam ≠ 0)
    (hcard : |(subarrayModulus alpha₁ M₁).det| = |(subarrayModulus alpha₂ M₂).det|)
    (hcs : CommonScalingCondition alpha₁ alpha₂ R lam M₁ M₂) :
    |alpha₁| = |alpha₂| ∧ |M₁.det| = |M₂.det| ∧ alpha₁ * M₁.det = alpha₂ * M₂.det := by
  rw [commonScalingCondition_def, scalingFactor_def, scalingFactor_def] at hcs
  field_simp at hcs
  have hdet_prod : alpha₁ * M₁.det = alpha₂ * M₂.det := by
    have h1 : R * lam * (alpha₂ * M₂.det) = R * lam * (alpha₁ * M₁.det) := by linarith
    exact (mul_left_cancel₀ hRlam h1).symm
  have habs_prod : |alpha₁| * |M₁.det| = |alpha₂| * |M₂.det| := by
    have h := congrArg abs hdet_prod
    rwa [abs_mul, abs_mul] at h
  rw [planar_modulus_det_abs, planar_modulus_det_abs] at hcard
  have hsq : |alpha₁| * (|alpha₂| * |M₂.det|) = |alpha₂| * (|alpha₂| * |M₂.det|) := by
    calc |alpha₁| * (|alpha₂| * |M₂.det|)
        = |alpha₁| * (|alpha₁| * |M₁.det|) := by rw [← habs_prod]
      _ = alpha₁ ^ 2 * |M₁.det| := by rw [← mul_assoc, ← sq, sq_abs]
      _ = alpha₂ ^ 2 * |M₂.det| := hcard
      _ = |alpha₂| * (|alpha₂| * |M₂.det|) := by rw [← sq_abs, sq, mul_assoc]
  have hpos : |alpha₂| * |M₂.det| ≠ 0 :=
    mul_ne_zero (abs_ne_zero.mpr hα₂) (abs_ne_zero.mpr hM₂)
  have hα_abs_eq : |alpha₁| = |alpha₂| := mul_right_cancel₀ hpos hsq
  refine ⟨hα_abs_eq, ?_, hdet_prod⟩
  rw [hα_abs_eq] at habs_prod
  exact mul_left_cancel₀ (abs_ne_zero.mpr hα₂) habs_prod

/-- Equal-element-count common-scaling characterization in 2D (`part2.tex:722–736`):
under the paper's standing positivity convention $\alpha_1, \alpha_2 > 0$ and nonsingular generator
matrices $\mathbf{M}_1, \mathbf{M}_2$, equal antenna counts
$|\det(\mathbf{N}_1)| = |\det(\mathbf{N}_2)|$ and common scaling $\beta_1 = \beta_2$ imply
$\alpha_1 = \alpha_2$ and $\det(\mathbf{M}_1) = \det(\mathbf{M}_2)$. -/
theorem planar_common_scaling_equal_elements {alpha₁ alpha₂ R lam : ℝ}
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hα₁ : 0 < alpha₁) (hα₂ : 0 < alpha₂) (hM₁ : M₁.det ≠ 0) (hM₂ : M₂.det ≠ 0)
    (hRlam : R * lam ≠ 0)
    (hcard : |(subarrayModulus alpha₁ M₁).det| = |(subarrayModulus alpha₂ M₂).det|)
    (hcs : CommonScalingCondition alpha₁ alpha₂ R lam M₁ M₂) :
    alpha₁ = alpha₂ ∧ M₁.det = M₂.det := by
  rcases planar_common_scaling_equal_elements_abs hα₁.ne' hα₂.ne' hM₁ hM₂ hRlam hcard hcs with
    ⟨hα_abs, _, hdet_prod⟩
  rw [abs_of_pos hα₁, abs_of_pos hα₂] at hα_abs
  refine ⟨hα_abs, ?_⟩
  rw [hα_abs] at hdet_prod
  exact mul_left_cancel₀ hα₂.ne' hdet_prod

/-- Sign-flip example showing that positivity of $\alpha_1, \alpha_2$ cannot be dropped in
`planar_common_scaling_equal_elements`: $\alpha_1 = 1$, $\mathbf{M}_1 = \mathbf{I}$ and
$\alpha_2 = -1$, $\mathbf{M}_2 = \mathrm{diag}(-1, 1)$ have equal element counts and common
scaling, yet $\alpha_1 \ne \alpha_2$ and $\det(\mathbf{M}_1) \ne \det(\mathbf{M}_2)$. -/
theorem planar_common_scaling_sign_flip_example {R lam : ℝ} :
    let alpha₁ : ℝ := 1
    let alpha₂ : ℝ := -1
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, 1]
    |(subarrayModulus alpha₁ M₁).det| = |(subarrayModulus alpha₂ M₂).det| ∧
      CommonScalingCondition alpha₁ alpha₂ R lam M₁ M₂ ∧
      alpha₁ ≠ alpha₂ ∧ M₁.det ≠ M₂.det := by
  dsimp only
  have hdet₁ : (!![(1 : ℝ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [Matrix.det_fin_two]; norm_num
  have hdet₂ : (!![(-1 : ℝ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
    rw [Matrix.det_fin_two]; norm_num
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · rw [planar_modulus_det_abs, planar_modulus_det_abs, hdet₁, hdet₂]
    norm_num
  · rw [commonScalingCondition_def, scalingFactor_def, scalingFactor_def, hdet₁, hdet₂]
    ring
  · rw [hdet₁, hdet₂]
    norm_num

end PlanarEqualElementCommonScaling

section ExampleOneCommonScalingPlanar

/-- First subarray lattice generator matrix $\mathbf{M}_1 = \mathrm{diag}(1, 4)$ in Example 1. -/
@[nolint defsWithUnderscore]
def ex1M₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ), 0; 0, 4]

/-- Second subarray lattice generator matrix $\mathbf{M}_2 = \mathrm{diag}(4, 1)$ in Example 1. -/
@[nolint defsWithUnderscore]
def ex1M₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(4 : ℝ), 0; 0, 1]

/-- First 2D-DFT integer matrix modulus $\mathbf{N}_1 = \mathrm{diag}(20, 5)$ in Example 1. -/
@[nolint defsWithUnderscore]
def ex1N₁ : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(20 : ℤ), 0; 0, 5]

/-- Second 2D-DFT integer matrix modulus $\mathbf{N}_2 = \mathrm{diag}(5, 20)$ in Example 1. -/
@[nolint defsWithUnderscore]
def ex1N₂ : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(5 : ℤ), 0; 0, 20]

/-- Least common right multiple $\mathbf{R}_f = \mathrm{diag}(-20, 20)$ of $\mathbf{N}_1$ and
$\mathbf{N}_2$ in Example 1 (`part2.tex:815–821`, Eq. (51)). -/
@[nolint defsWithUnderscore]
def ex1Rf : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(-20 : ℤ), 0; 0, 20]

/-- Physical antenna grid coordinates in $\mathbb{Z}^2$ of the first planar subarray in
Example 1, given by $\mathbf{M}_1 \mathbf{u} = [u_0, 4 u_1]^\top$ for
$\mathbf{u} \in \{0,\dots,19\} \times \{0,\dots,4\}$. -/
@[nolint defsWithUnderscore]
def ex1Array₁ : Finset (Fin 2 → ℤ) :=
  (Finset.Ico (0 : ℤ) 20 ×ˢ Finset.Ico (0 : ℤ) 5).image (fun u : ℤ × ℤ ↦ ![u.1, 4 * u.2])

/-- Physical antenna grid coordinates in $\mathbb{Z}^2$ of the second planar subarray in
Example 1, given by $\mathbf{M}_2 \mathbf{u} = [4 u_0, u_1]^\top$ for
$\mathbf{u} \in \{0,\dots,4\} \times \{0,\dots,19\}$. -/
@[nolint defsWithUnderscore]
def ex1Array₂ : Finset (Fin 2 → ℤ) :=
  (Finset.Ico (0 : ℤ) 5 ×ˢ Finset.Ico (0 : ℤ) 20).image (fun u : ℤ × ℤ ↦ ![4 * u.1, u.2])

theorem ex1M₁_det : ex1M₁.det = 4 := by
  rw [ex1M₁, Matrix.det_fin_two]
  norm_num

theorem ex1M₂_det : ex1M₂.det = 4 := by
  rw [ex1M₂, Matrix.det_fin_two]
  norm_num

/-- Verification of $\mathbf{N}_1 = 5\,\mathrm{adj}(\mathbf{M}_1^\top) = \mathrm{diag}(20, 5)$
in Example 1. -/
theorem ex1_subarrayModulus_one : subarrayModulus 5 ex1M₁ = ex1N₁.map Int.cast := by
  ext i j
  rw [subarrayModulus_def, ex1M₁, ex1N₁, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Verification of $\mathbf{N}_2 = 5\,\mathrm{adj}(\mathbf{M}_2^\top) = \mathrm{diag}(5, 20)$
in Example 1. -/
theorem ex1_subarrayModulus_two : subarrayModulus 5 ex1M₂ = ex1N₂.map Int.cast := by
  ext i j
  rw [subarrayModulus_def, ex1M₂, ex1N₂, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Common scaling factor $\beta_1 = \beta_2 = \frac{R\lambda}{20}$ in Example 1
(`part2.tex:796–798`, Eq. (50)). -/
theorem ex1_scalingFactor_one (R lam : ℝ) :
    scalingFactor 5 R lam ex1M₁ = R * lam / 20 := by
  rw [scalingFactor_def, ex1M₁_det]
  ring

theorem ex1_scalingFactor_two (R lam : ℝ) :
    scalingFactor 5 R lam ex1M₂ = R * lam / 20 := by
  rw [scalingFactor_def, ex1M₂_det]
  ring

theorem ex1_commonScalingCondition (R lam : ℝ) :
    CommonScalingCondition 5 5 R lam ex1M₁ ex1M₂ := by
  rw [commonScalingCondition_def, ex1_scalingFactor_one, ex1_scalingFactor_two]

/-- Verification that $\mathbf{R}_f = \mathrm{diag}(-20, 20)$ is a least common right multiple of
$\mathbf{N}_1$ and $\mathbf{N}_2$ in Example 1 (`part2.tex:815–821`, Eq. (51)). -/
theorem ex1_isLcrm : IsLcrm ex1N₁ ex1N₂ ex1Rf := by
  rw [isLcrm_def]
  simp only [leftMatrixDvd_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ex1Rf, Matrix.det_fin_two]
    norm_num
  · refine ⟨!![(-1 : ℤ), 0; 0, 4], ?_⟩
    ext i j; rw [ex1Rf, ex1N₁]; fin_cases i <;> fin_cases j <;> decide
  · refine ⟨!![(-4 : ℤ), 0; 0, 1], ?_⟩
    ext i j; rw [ex1Rf, ex1N₂]; fin_cases i <;> fin_cases j <;> decide
  · rintro M ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨!![-A 0 0, -A 0 1; B 1 0, B 1 1], ?_⟩
    ext i j
    have hAij := congrFun (congrFun hA i) j
    have hBij := congrFun (congrFun hB i) j
    rw [ex1N₁, Matrix.mul_apply, Fin.sum_univ_two] at hAij
    rw [ex1N₂, Matrix.mul_apply, Fin.sum_univ_two] at hBij
    rw [ex1Rf, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp at hAij hBij ⊢ <;> omega

/-- Exact description of the fundamental parallelepiped
$\mathcal{N}(\mathbf{R}_f) = \{[-k_1, k_2]^\top : k_1, k_2 \in \{0,\dots,19\}\}$ in Example 1
(`part2.tex:824–834`). -/
theorem ex1_mem_fpdIntSet_iff (k : Fin 2 → ℤ) :
    k ∈ fpdIntSet ex1Rf ↔
      ∃ k₁ k₂ : ℤ, 0 ≤ k₁ ∧ k₁ < 20 ∧ 0 ≤ k₂ ∧ k₂ < 20 ∧ k = ![-k₁, k₂] := by
  rw [mem_fpdIntSet_iff]
  constructor
  · rintro ⟨x, hx, hkx⟩
    have hx₀ := hx 0
    have hx₁ := hx 1
    have h0 := congrFun hkx 0
    have h1 := congrFun hkx 1
    rw [ex1Rf, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    simp only [intVecToReal_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_neg,
      Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero, zero_add] at h0 h1
    refine ⟨-k 0, k 1, ?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast (show (0 : ℝ) ≤ ((-k 0 : ℤ) : ℝ) by push_cast; linarith)
    · exact_mod_cast (show ((-k 0 : ℤ) : ℝ) < (20 : ℤ) by push_cast; linarith)
    · exact_mod_cast (show (0 : ℝ) ≤ (k 1 : ℝ) by linarith)
    · exact_mod_cast (show (k 1 : ℝ) < (20 : ℤ) by push_cast; linarith)
    · ext i; fin_cases i <;> simp
  · rintro ⟨k₁, k₂, hk₁0, hk₁20, hk₂0, hk₂20, rfl⟩
    refine ⟨![(k₁ : ℝ) / 20, (k₂ : ℝ) / 20], ?_, ?_⟩
    · intro i
      have hk₁0' : (0 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁0
      have hk₁20' : (k₁ : ℝ) < 20 := by exact_mod_cast hk₁20
      have hk₂0' : (0 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₂0
      have hk₂20' : (k₂ : ℝ) < 20 := by exact_mod_cast hk₂20
      fin_cases i <;> simp <;> constructor <;> linarith
    · ext i
      rw [ex1Rf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases i <;> simp <;> ring

/-- Unambiguous range correspondence in Example 1 (`part2.tex:836–840`, Eq. (52)): for
$R\lambda > 0$, $\mathbf{g} = [-\Delta_{\mathrm{shift}}\Delta_x, z_0]^\top =
\frac{R\lambda}{20}\mathbf{x}$ with $-x_0, x_1 \in [0, 20)$ holds if and only if
$\Delta_{\mathrm{shift}}\Delta_x \in [0, R\lambda)$ and $z_0 \in [0, R\lambda)$. -/
theorem ex1_unambiguous_range_iff {R lam deltaShift deltaX z₀ : ℝ} (hRlam : 0 < R * lam) :
    (∃ x : Fin 2 → ℝ,
      (0 ≤ -x 0 ∧ -x 0 < 20 ∧ 0 ≤ x 1 ∧ x 1 < 20) ∧
      targetParamVec deltaShift deltaX z₀ = (R * lam / 20) • x) ↔
      0 ≤ deltaShift * deltaX ∧ deltaShift * deltaX < R * lam ∧ 0 ≤ z₀ ∧ z₀ < R * lam := by
  have hβ : 0 < R * lam / 20 := by linarith
  constructor
  · rintro ⟨x, ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi⟩, hg⟩
    have hg0 := congrFun hg 0
    have hg1 := congrFun hg 1
    simp only [targetParamVec_zero, targetParamVec_one, Pi.smul_apply, smul_eq_mul] at hg0 hg1
    have hshift_eq : deltaShift * deltaX = (R * lam / 20) * (-x 0) := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hshift_eq]; exact mul_nonneg hβ.le hx0_lo
    · rw [hshift_eq]
      calc (R * lam / 20) * (-x 0) < (R * lam / 20) * 20 := mul_lt_mul_of_pos_left hx0_hi hβ
        _ = R * lam := by ring
    · rw [hg1]; exact mul_nonneg hβ.le hx1_lo
    · rw [hg1]
      calc (R * lam / 20) * x 1 < (R * lam / 20) * 20 := mul_lt_mul_of_pos_left hx1_hi hβ
        _ = R * lam := by ring
  · rintro ⟨hs_lo, hs_hi, hz_lo, hz_hi⟩
    have hRne : R * lam ≠ 0 := hRlam.ne'
    refine ⟨![-(deltaShift * deltaX) * 20 / (R * lam), z₀ * 20 / (R * lam)], ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, neg_mul, neg_div, neg_neg]
        exact div_nonneg (mul_nonneg hs_lo (by norm_num)) hRlam.le
      · simp only [Matrix.cons_val_zero, neg_mul, neg_div, neg_neg]
        rw [div_lt_iff₀ hRlam]; linarith
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact div_nonneg (mul_nonneg hz_lo (by norm_num)) hRlam.le
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [div_lt_iff₀ hRlam]; linarith
    · ext i
      fin_cases i <;> simp [hRne]
      ring

/-- Physical antenna positions of `ex1Array₁` match $\mathbf{M}_1 \mathbf{u}$. -/
theorem ex1_antennaPosition_one (u : ℤ × ℤ) :
    antennaPosition ex1M₁ ![u.1, u.2] = intVecToReal ![u.1, 4 * u.2] := by
  ext i
  rw [antennaPosition_def, ex1M₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp

/-- Physical antenna positions of `ex1Array₂` match $\mathbf{M}_2 \mathbf{u}$. -/
theorem ex1_antennaPosition_two (u : ℤ × ℤ) :
    antennaPosition ex1M₂ ![u.1, u.2] = intVecToReal ![4 * u.1, u.2] := by
  ext i
  rw [antennaPosition_def, ex1M₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp

private theorem linearPair_injective {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective (fun u : ℤ × ℤ ↦ (![a * u.1, b * u.2] : Fin 2 → ℤ)) := by
  intro u v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  ext
  · exact mul_left_cancel₀ ha h0
  · exact mul_left_cancel₀ hb h1

/-- Subarray 1 in Example 1 has $20 \times 5 = 100$ antenna elements. -/
theorem ex1Array₁_card : ex1Array₁.card = 100 := by
  have hinj : Function.Injective (fun u : ℤ × ℤ ↦ (![u.1, 4 * u.2] : Fin 2 → ℤ)) := by
    simpa only [one_mul] using linearPair_injective (by decide : (1 : ℤ) ≠ 0) (by decide)
  rw [ex1Array₁, Finset.card_image_of_injective _ hinj, Finset.card_product]
  simp

/-- Subarray 2 in Example 1 has $5 \times 20 = 100$ antenna elements. -/
theorem ex1Array₂_card : ex1Array₂.card = 100 := by
  have hinj : Function.Injective (fun u : ℤ × ℤ ↦ (![4 * u.1, u.2] : Fin 2 → ℤ)) := by
    simpa only [one_mul] using linearPair_injective (by decide) (by decide : (1 : ℤ) ≠ 0)
  rw [ex1Array₂, Finset.card_image_of_injective _ hinj, Finset.card_product]
  simp

private theorem ex1Array_inter_eq :
    ex1Array₁ ∩ ex1Array₂ =
      (Finset.Ico (0 : ℤ) 5 ×ˢ Finset.Ico (0 : ℤ) 5).image
        (fun u : ℤ × ℤ ↦ ![4 * u.1, 4 * u.2]) := by
  ext p
  simp only [ex1Array₁, ex1Array₂, Finset.mem_inter, Finset.mem_image, Finset.mem_product,
    Finset.mem_Ico, Prod.exists]
  constructor
  · rintro ⟨⟨a₀, a₁, ⟨ha₀, ha₁⟩, rfl⟩, ⟨b₀, b₁, ⟨hb₀, hb₁⟩, hp⟩⟩
    have h0 := congrFun hp 0
    simp only [Matrix.cons_val_zero] at h0
    refine ⟨b₀, a₁, ⟨hb₀, ha₁⟩, ?_⟩
    ext i; fin_cases i <;> simp [h0]
  · rintro ⟨u₀, u₁, ⟨hu₀, hu₁⟩, rfl⟩
    refine ⟨⟨4 * u₀, u₁, ⟨by omega, hu₁⟩, rfl⟩, ⟨u₀, 4 * u₁, ⟨hu₀, by omega⟩, rfl⟩⟩

/-- The two subarrays in Example 1 share $5 \times 5 = 25$ common antenna elements. -/
theorem ex1Array_inter_card : (ex1Array₁ ∩ ex1Array₂).card = 25 := by
  rw [ex1Array_inter_eq,
    Finset.card_image_of_injective _ (linearPair_injective (by decide) (by decide)),
    Finset.card_product]
  simp

/-- The union of the two subarrays in Example 1 contains $100 + 100 - 25 = 175$ physical
antenna elements. -/
theorem ex1Array_union_card : (ex1Array₁ ∪ ex1Array₂).card = 175 := by
  have h := Finset.card_union_add_card_inter ex1Array₁ ex1Array₂
  rw [ex1Array₁_card, ex1Array₂_card, ex1Array_inter_card] at h
  omega

/-- Every antenna element in `ex1Array₁ ∪ ex1Array₂` lies inside the $19 \times 19$ platform
$[0, 19]^2$ (Example 1, line 780). -/
theorem ex1Array_mem_bounds {p : Fin 2 → ℤ} (hp : p ∈ ex1Array₁ ∪ ex1Array₂) :
    0 ≤ p 0 ∧ p 0 ≤ 19 ∧ 0 ≤ p 1 ∧ p 1 ≤ 19 := by
  simp only [Finset.mem_union, ex1Array₁, ex1Array₂, Finset.mem_image, Finset.mem_product,
    Finset.mem_Ico, Prod.exists] at hp
  rcases hp with ⟨a₀, a₁, ⟨ha₀, ha₁⟩, rfl⟩ | ⟨b₀, b₁, ⟨hb₀, hb₁⟩, rfl⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    omega

private theorem one_le_sq_of_int_ne {a b : ℤ} (hab : a ≠ b) :
    (1 : ℝ) ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
  have habs : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
    have : (1 : ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr hab)
    exact_mod_cast this
  nlinarith [sq_abs ((a : ℝ) - (b : ℝ)), abs_nonneg ((a : ℝ) - (b : ℝ))]

/-- Any two distinct integer grid points have Euclidean distance at least $1$. -/
theorem one_le_planarDist_intVecToReal {p q : Fin 2 → ℤ} (hpq : p ≠ q) :
    1 ≤ planarDist (intVecToReal p) (intVecToReal q) := by
  rw [planarDist_def]
  have hcoord : p 0 ≠ q 0 ∨ p 1 ≠ q 1 := by
    by_contra h
    push Not at h
    exact hpq (by ext i; fin_cases i <;> [exact h.1; exact h.2])
  have hsq : (1 : ℝ) ≤ (intVecToReal p 0 - intVecToReal q 0) ^ 2 +
      (intVecToReal p 1 - intVecToReal q 1) ^ 2 := by
    simp only [intVecToReal_apply]
    rcases hcoord with h0 | h1
    · linarith [one_le_sq_of_int_ne h0, sq_nonneg ((p 1 : ℝ) - (q 1 : ℝ))]
    · linarith [one_le_sq_of_int_ne h1, sq_nonneg ((p 0 : ℝ) - (q 0 : ℝ))]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Distinct antenna elements in Example 1 have minimum spacing at least $1$. -/
theorem ex1Array_min_spacing {p q : Fin 2 → ℤ}
    (_hp : p ∈ ex1Array₁ ∪ ex1Array₂) (_hq : q ∈ ex1Array₁ ∪ ex1Array₂) (hpq : p ≠ q) :
    1 ≤ planarDist (intVecToReal p) (intVecToReal q) :=
  one_le_planarDist_intVecToReal hpq

/-- Componentwise reconstruction error bounds in Example 1
(`part2.tex:843–855`, Eq. (53)–(54)):
from $\|\hat{\mathbf{g}} - \mathbf{g}\|_\infty \le \frac{R\lambda}{40}$ with $\Delta_x > 0$, we
obtain $|\hat{\Delta}_{\mathrm{shift}} - \Delta_{\mathrm{shift}}| \le \frac{R\lambda}{40\Delta_x}$
for $\hat{\Delta}_{\mathrm{shift}} = -\hat{g}_0 / \Delta_x$ and $|\hat{z}_0 - z_0| \le
\frac{R\lambda}{40}$ for $\hat{z}_0 = \hat{g}_1$. -/
theorem ex1_param_error_bounds {R lam deltaShift deltaX z₀ : ℝ} {gHat : Fin 2 → ℝ}
    (hdx : 0 < deltaX)
    (herr : ‖gHat - targetParamVec deltaShift deltaX z₀‖ ≤ R * lam / 40) :
    |-gHat 0 / deltaX - deltaShift| ≤ R * lam / (40 * deltaX) ∧
      |gHat 1 - z₀| ≤ R * lam / 40 := by
  have h0 : |gHat 0 - (-deltaShift * deltaX)| ≤ R * lam / 40 := by
    have h := norm_le_pi_norm (gHat - targetParamVec deltaShift deltaX z₀) 0
    simp only [Pi.sub_apply, targetParamVec_zero, Real.norm_eq_abs] at h
    exact h.trans herr
  have h1 : |gHat 1 - z₀| ≤ R * lam / 40 := by
    have h := norm_le_pi_norm (gHat - targetParamVec deltaShift deltaX z₀) 1
    simp only [Pi.sub_apply, targetParamVec_one, Real.norm_eq_abs] at h
    exact h.trans herr
  refine ⟨?_, h1⟩
  have hid : -gHat 0 / deltaX - deltaShift = -(gHat 0 - (-deltaShift * deltaX)) / deltaX := by
    field_simp
    ring
  rw [hid, abs_div, abs_neg, abs_of_pos hdx]
  calc |gHat 0 - (-deltaShift * deltaX)| / deltaX ≤ (R * lam / 40) / deltaX :=
      div_le_div_of_nonneg_right h0 hdx.le
    _ = R * lam / (40 * deltaX) := by ring

end ExampleOneCommonScalingPlanar

section ExampleTwoSeparatedBaseline

/-- Real-valued least common multiple $\mathrm{LCM}(a, b)$ of two real moduli, defined as the
infimum of positive common integer multiples
$\{c > 0 : \exists m, n \in \mathbb{N}_+,\, c = m a = n b\}$. -/
@[nolint defsWithUnderscore]
noncomputable def realLcm (a b : ℝ) : ℝ :=
  sInf {c : ℝ | 0 < c ∧ (∃ m : ℕ, 0 < m ∧ c = (m : ℝ) * a) ∧
    (∃ n : ℕ, 0 < n ∧ c = (n : ℝ) * b)}

theorem realLcm_def (a b : ℝ) :
    realLcm a b =
      sInf {c : ℝ | 0 < c ∧ (∃ m : ℕ, 0 < m ∧ c = (m : ℝ) * a) ∧
        (∃ n : ℕ, 0 < n ∧ c = (n : ℝ) * b)} := by
  rfl

/-- For any positive real scale $u > 0$, $\mathrm{LCM}(u / 2, u / 3) = u$. -/
theorem realLcm_div_two_three {u : ℝ} (hu : 0 < u) :
    realLcm (u / 2) (u / 3) = u := by
  rw [realLcm_def]
  set S : Set ℝ :=
    {c : ℝ | 0 < c ∧ (∃ m : ℕ, 0 < m ∧ c = (m : ℝ) * (u / 2)) ∧
      (∃ n : ℕ, 0 < n ∧ c = (n : ℝ) * (u / 3))}
  have hu_mem : u ∈ S := by
    refine ⟨hu, ⟨2, by norm_num, ?_⟩, ⟨3, by norm_num, ?_⟩⟩ <;> push_cast <;> ring
  have hS_lb : ∀ c ∈ S, u ≤ c := by
    rintro c ⟨_, ⟨m, hmpos, hcm⟩, ⟨n, _, hcn⟩⟩
    have hmul : (3 * m : ℝ) = (2 * n : ℝ) := by
      have h1 : (m : ℝ) * (u / 2) = (n : ℝ) * (u / 3) := hcm.symm.trans hcn
      have h2 : u * (3 * (m : ℝ) - 2 * (n : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h0 | hdiff
      · exact absurd h0 hu.ne'
      · linarith
    have hnat : 3 * m = 2 * n := by exact_mod_cast hmul
    have hm2 : 2 ≤ m := by omega
    have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    calc u = (2 : ℝ) * (u / 2) := by ring
      _ ≤ (m : ℝ) * (u / 2) := mul_le_mul_of_nonneg_right hm2r (by linarith)
      _ = c := hcm.symm
  exact le_antisymm (csInf_le ⟨u, hS_lb⟩ hu_mem) (le_csInf ⟨u, hu_mem⟩ hS_lb)

/-- Cross-range shift reconstruction error bound $\frac{5 R \lambda}{24 N_{\mathrm{DFT}} \Delta_x}$
in the separated one-dimensional baseline design (`part2.tex:878–882`, Eq. (58)). -/
@[nolint defsWithUnderscore]
noncomputable def sepShiftErrorBound (R lam deltaX : ℝ) (nDft : ℕ) : ℝ :=
  5 * R * lam / (24 * (nDft : ℝ) * deltaX)

theorem sepShiftErrorBound_def (R lam deltaX : ℝ) (nDft : ℕ) :
    sepShiftErrorBound R lam deltaX nDft = 5 * R * lam / (24 * (nDft : ℝ) * deltaX) := by
  rfl

/-- Horizontal subarray 1 in Example 2: 7 elements at
$\{0, 2, 4, 6, 8, 10, 12\} \times \{0\}$. -/
@[nolint defsWithUnderscore]
def ex2HorizArray₁ : Finset (Fin 2 → ℤ) :=
  (Finset.Ico (0 : ℤ) 7).image (fun m : ℤ ↦ ![2 * m, 0])

/-- Horizontal subarray 2 in Example 2: 7 elements at
$\{0, 3, 6, 9, 12, 15, 18\} \times \{0\}$. -/
@[nolint defsWithUnderscore]
def ex2HorizArray₂ : Finset (Fin 2 → ℤ) :=
  (Finset.Ico (0 : ℤ) 7).image (fun m : ℤ ↦ ![3 * m, 0])

/-- Vertical cross-track interferometer pair in Example 2:
2 elements at $\{(0, 0), (0, 1)\}$. -/
@[nolint defsWithUnderscore]
def ex2VertArray : Finset (Fin 2 → ℤ) :=
  (Finset.Ico (0 : ℤ) 2).image (fun m : ℤ ↦ ![0, m])

/-- First scalar modulus $L_1 = \frac{R\lambda}{2\Delta_x}$ in Example 2
(`part2.tex:862–866`, Eq. (55)). -/
theorem ex2_oneDimModulus_one (R lam deltaX : ℝ) :
    oneDimModulus R lam deltaX 2 = R * lam / (2 * deltaX) := by
  rw [oneDimModulus_def]
  ring

/-- Second scalar modulus $L_2 = \frac{R\lambda}{3\Delta_x}$ in Example 2
(`part2.tex:862–866`, Eq. (55)). -/
theorem ex2_oneDimModulus_two (R lam deltaX : ℝ) :
    oneDimModulus R lam deltaX 3 = R * lam / (3 * deltaX) := by
  rw [oneDimModulus_def]
  ring

/-- Sum of scalar moduli $L_1 + L_2 = \frac{5R\lambda}{6\Delta_x}$ entering the robust recovery
condition $N_{\mathrm{DFT}} > L_1 + L_2$ (`part2.tex:874–876`, Eq. (57)). -/
theorem ex2_oneDimModulus_sum (R lam deltaX : ℝ) :
    oneDimModulus R lam deltaX 2 + oneDimModulus R lam deltaX 3 =
      5 * R * lam / (6 * deltaX) := by
  rw [ex2_oneDimModulus_one, ex2_oneDimModulus_two]
  ring

/-- Real-valued least common multiple $\mathrm{LCM}(L_1, L_2) = \frac{R\lambda}{\Delta_x}$ in
Example 2 (`part2.tex:868–872`, Eq. (56)). -/
theorem ex2_oneDimModulus_lcm {R lam deltaX : ℝ} (hRlam : 0 < R * lam) (hdx : 0 < deltaX) :
    realLcm (oneDimModulus R lam deltaX 2) (oneDimModulus R lam deltaX 3) =
      R * lam / deltaX := by
  rw [ex2_oneDimModulus_one, ex2_oneDimModulus_two]
  have h1 : R * lam / (2 * deltaX) = (R * lam / deltaX) / 2 := by ring
  have h2 : R * lam / (3 * deltaX) = (R * lam / deltaX) / 3 := by ring
  rw [h1, h2]
  exact realLcm_div_two_three (div_pos hRlam hdx)

/-- Unambiguous shift range $\Delta_x \mathrm{LCM}(L_1, L_2) = R\lambda$ in Example 2
(`part2.tex:868–872`, Eq. (56)). -/
theorem ex2_unambiguous_shift_range {R lam deltaX : ℝ}
    (hRlam : 0 < R * lam) (hdx : 0 < deltaX) :
    deltaX * realLcm (oneDimModulus R lam deltaX 2) (oneDimModulus R lam deltaX 3) =
      R * lam := by
  rw [ex2_oneDimModulus_lcm hRlam hdx]
  field_simp

/-- Interval identity $[0, \Delta_x \mathrm{LCM}(L_1, L_2)) = [0, R\lambda)$ in Example 2
(`part2.tex:868–872`, Eq. (56)). -/
theorem ex2_unambiguous_shift_range_Ico {R lam deltaX : ℝ}
    (hRlam : 0 < R * lam) (hdx : 0 < deltaX) :
    Set.Ico 0 (deltaX * realLcm (oneDimModulus R lam deltaX 2) (oneDimModulus R lam deltaX 3)) =
      Set.Ico 0 (R * lam) := by
  rw [ex2_unambiguous_shift_range hRlam hdx]

private theorem horizLine_injective {c : ℤ} (hc : c ≠ 0) :
    Function.Injective (fun m : ℤ ↦ (![c * m, 0] : Fin 2 → ℤ)) := by
  intro a b h
  have h0 := congrFun h 0
  simp only [Matrix.cons_val_zero] at h0
  exact mul_left_cancel₀ hc h0

theorem ex2HorizArray₁_card : ex2HorizArray₁.card = 7 := by
  rw [ex2HorizArray₁, Finset.card_image_of_injective _ (horizLine_injective (by decide))]
  simp

theorem ex2HorizArray₂_card : ex2HorizArray₂.card = 7 := by
  rw [ex2HorizArray₂, Finset.card_image_of_injective _ (horizLine_injective (by decide))]
  simp

theorem ex2VertArray_card : ex2VertArray.card = 2 := by
  have hinj : Function.Injective (fun m : ℤ ↦ (![0, m] : Fin 2 → ℤ)) := by
    intro a b h
    simpa only [Matrix.cons_val_one, Matrix.cons_val_fin_one] using congrFun h 1
  rw [ex2VertArray, Finset.card_image_of_injective _ hinj]
  simp

/-- All antennas in the separated 1D design of Example 2 lie inside the $19 \times 19$ platform
$[0, 19]^2$ (Example 2, line 859). -/
theorem ex2Array_mem_bounds {p : Fin 2 → ℤ}
    (hp : p ∈ ex2HorizArray₁ ∪ ex2HorizArray₂ ∪ ex2VertArray) :
    0 ≤ p 0 ∧ p 0 ≤ 19 ∧ 0 ≤ p 1 ∧ p 1 ≤ 19 := by
  simp only [Finset.mem_union, ex2HorizArray₁, ex2HorizArray₂, ex2VertArray, Finset.mem_image,
    Finset.mem_Ico] at hp
  rcases hp with (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    omega

/-- Distinct antenna elements in Example 2 have minimum spacing at least $1$. -/
theorem ex2Array_min_spacing {p q : Fin 2 → ℤ}
    (_hp : p ∈ ex2HorizArray₁ ∪ ex2HorizArray₂ ∪ ex2VertArray)
    (_hq : q ∈ ex2HorizArray₁ ∪ ex2HorizArray₂ ∪ ex2VertArray) (hpq : p ≠ q) :
    1 ≤ planarDist (intVecToReal p) (intVecToReal q) :=
  one_le_planarDist_intVecToReal hpq

/-- **Comparison of shift reconstruction error bounds at $N_{\mathrm{DFT}} = 7$**
(Section IV-A, line 903): without zero padding ($N_{\mathrm{DFT}} = 7$), the planar common-scaling
design achieves a strictly smaller cross-range shift error bound $\frac{R\lambda}{40\Delta_x}$
than the separated one-dimensional scheme's $\frac{5R\lambda}{24 \cdot 7 \cdot \Delta_x}$. -/
theorem ex1_beats_ex2_shift_error_at_seven {R lam deltaX : ℝ}
    (hRlam : 0 < R * lam) (hdx : 0 < deltaX) :
    R * lam / (40 * deltaX) < sepShiftErrorBound R lam deltaX 7 := by
  rw [sepShiftErrorBound_def]
  push_cast
  have h1 : R * lam / (40 * deltaX) = (21 / 840 : ℝ) * (R * lam / deltaX) := by ring
  have h2 : 5 * R * lam / (24 * 7 * deltaX) = (25 / 840 : ℝ) * (R * lam / deltaX) := by ring
  rw [h1, h2]
  exact mul_lt_mul_of_pos_right (by norm_num) (div_pos hRlam hdx)

/-- End-to-end instantiation of Theorem 1 on the
common-scaling planar array design of Example 1. -/
theorem ex1_noiseless_recovery_instantiation {R lam : ℝ} (hRlam : 0 < R * lam)
    (g : Fin 2 → ℝ) {r₁ r₂ : Fin 2 → ℤ}
    (hfInt : vecRound (freqVec 5 R lam ex1M₁ g) ∈ fpdIntSet ex1Rf)
    (hcong₁ : MatrixCongruent ex1N₁ (vecRound (freqVec 5 R lam ex1M₁ g)) r₁)
    (hcong₂ : MatrixCongruent ex1N₂ (vecRound (freqVec 5 R lam ex1M₂ g)) r₂) :
    let fInt := vecRound (freqVec 5 R lam ex1M₁ g)
    exactMdcrtDecode ex1N₁ ex1N₂ ex1Rf r₁ r₂ = fInt ∧
      ‖(R * lam / 20) • intVecToReal fInt - g‖ ≤ R * lam / 40 := by
  dsimp only
  have h5M₁ : (5 : ℝ) * ex1M₁.det ≠ 0 := by rw [ex1M₁_det]; norm_num
  rcases common_scaling_noiseless_recovery (ex1_commonScalingCondition R lam) h5M₁ hRlam.ne'
    ex1_isLcrm g hfInt hcong₁ hcong₂ with ⟨hdec, _, herr⟩
  rw [ex1_scalingFactor_one, abs_of_pos (by linarith)] at herr
  have hdiv : R * lam / 20 / 2 = R * lam / 40 := by ring
  rw [hdiv] at herr
  exact ⟨hdec, herr⟩

end ExampleTwoSeparatedBaseline

end Papers.arxiv_2606_14911
