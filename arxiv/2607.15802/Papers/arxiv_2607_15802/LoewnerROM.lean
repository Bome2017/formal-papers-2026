module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "Analytical
   and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation", arXiv:2607.15802,
   https://arxiv.org/abs/2607.15802. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BarycentricRational
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Loewner Matrix Reduced-Order Modeling and Interpolation

Formalization of Section 3 of Alexander Zuyev and Julia Kalosha,
*Analytical and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation*
(`arXiv:2607.15802`, `Preprint.tex`).

## Main declarations

- `uniformGridNode`, `leftNode`, `rightNode`: uniform `2P`-point sampling grid on
  `[-2π i ν_max, 2π i ν_max] \ {0}` and its alternate splitting into left nodes `μᵢ = ω_{2i-1}`
  and right nodes `λⱼ = ω_{2j}`, with proofs that every node is nonzero and `μᵢ ≠ λⱼ`.
- `loewnerMat`, `shiftedLoewnerMat`: Loewner matrix `\mathbb{L}` and shifted Loewner matrix
  `\mathbb{M}` built on canonical `Complex.loewnerMatrix`, together with the fundamental Sylvester
  identities `\mathbb{M}_{ij} - λⱼ \mathbb{L}_{ij} = vᵢ` and
  `\mathbb{M}_{ij} - μᵢ \mathbb{L}_{ij} = wⱼ`.
- `romE`, `romA`, `romB`, `romC`, `romTransferFunction`: projected reduced-order realization
  `(\mathbf{E}, \mathbf{A}, \mathbf{B}, \mathbf{C})` given by
  `(-\mathbf{X}_r \mathbb{L} \mathbf{Y}_r, -\mathbf{X}_r \mathbb{M} \mathbf{Y}_r,
  \mathbf{X}_r \mathbb{V}, \mathbb{W} \mathbf{Y}_r)` and rational transfer function
  `\tilde{H}(s) = \mathbf{C}(s\mathbf{E} - \mathbf{A})^{-1}\mathbf{B}`.
- `romTransferFunction_interp_right`, `romTransferFunction_interp_left`,
  `fullOrderLoewner_interp_right`, `fullOrderLoewner_interp_left`: exact frequency-domain
  interpolation theorems `\tilde{H}(λⱼ) = wⱼ` and `\tilde{H}(μᵢ) = vᵢ`.
- `maxGridError`: discrete maximal approximation error `E_{\max} = \max |H(s) - \tilde{H}(s)|`
  over the sampled frequency grid.

## Source correspondence

- `Preprint.tex:384-390`: `uniformGridNode`, `leftNode`, `rightNode`, `uniformGridNode_ne_zero`,
  `leftNode_ne_rightNode`.
- `Preprint.tex:392-396`: `loewnerMat`, `shiftedLoewnerMat`, `shiftedLoewnerMat_sub_smul_right`,
  `shiftedLoewnerMat_sub_smul_left`.
- `Preprint.tex:408-410`: `romE`, `romA`, `romB`, `romC`, `romTransferFunction`, and the
  interpolation theorems (`romTransferFunction_interp_right`, `romTransferFunction_interp_left`,
  `fullOrderLoewner_interp_right`, `fullOrderLoewner_interp_left`).
- `Preprint.tex:428`: `maxGridError`.

## Formalization Notes

In `Preprint.tex:396`, the data vectors `\mathbb{V} = (v_i)_{i=1}^P` and
`\mathbb{W} = (w_j)_{j=1}^P` sampled at nodes
`s = \pm i \omega \in [-2\pi i \nu_{\max}, 2\pi i \nu_{\max}] \setminus \{0\}` are described as
real-valued, whereas for `d > 0` the transfer functions `H_1(s), H_2(s)` take
genuinely complex (non-real) values on the imaginary axis; we type `v, w : Fin P → ℂ`
accordingly. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_15802

open Matrix Complex

/-- Uniformly spaced frequency node `ω_l` (`l ∈ Fin (2 * P)`) on `[-2π i ν_max, 2π i ν_max]`
avoiding the origin (`Preprint.tex:384`). Indexing `l` from `0` to `2P - 1` maps `l` to
`2π i ν_max * (2l + 1 - 2P) / (2P - 1)`. -/
@[expose] noncomputable def uniformGridNode (P : ℕ) (νMax : ℝ) (l : Fin (2 * P)) : ℂ :=
  ((2 * Real.pi * νMax * ((2 * (l.val : ℝ) + 1 - 2 * (P : ℝ)) / (2 * (P : ℝ) - 1)) : ℝ) : ℂ) * I

theorem uniformGridNode_def (P : ℕ) (νMax : ℝ) (l : Fin (2 * P)) :
    uniformGridNode P νMax l =
      ((2 * Real.pi * νMax * ((2 * (l.val : ℝ) + 1 - 2 * (P : ℝ)) / (2 * (P : ℝ) - 1)) : ℝ) : ℂ) *
        I :=
  rfl

/-- Every node of the uniform `2P`-point sampling grid is nonzero for `P ≥ 1` and `ν_max > 0`
(`Preprint.tex:384`). -/
theorem uniformGridNode_ne_zero {P : ℕ} (hP : 1 ≤ P) {νMax : ℝ} (hν : 0 < νMax)
    (l : Fin (2 * P)) :
    uniformGridNode P νMax l ≠ 0 := by
  rw [uniformGridNode_def]
  refine mul_ne_zero ?_ I_ne_zero
  rw [ofReal_ne_zero]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (ne_of_gt hν)) ?_
  have hden : (2 * (P : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
    linarith
  refine div_ne_zero ?_ hden
  intro hnum
  have hint : ((2 * (l.val : ℤ) + 1 - 2 * (P : ℤ) : ℤ) : ℝ) = 0 := by
    push_cast
    exact hnum
  have hzero : (2 * (l.val : ℤ) + 1 - 2 * (P : ℤ)) = 0 := Int.cast_eq_zero.mp hint
  omega

/-- Each grid node lies in the closed imaginary interval `[-2π i ν_max, 2π i ν_max]`. -/
theorem norm_uniformGridNode_le {P : ℕ} (hP : 1 ≤ P) {νMax : ℝ} (hν : 0 < νMax)
    (l : Fin (2 * P)) :
    ‖uniformGridNode P νMax l‖ ≤ 2 * Real.pi * νMax := by
  rw [uniformGridNode_def, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (mul_pos two_pos Real.pi_pos) hν)]
  have hP' : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
  have hden : 0 < 2 * (P : ℝ) - 1 := by linarith
  have hl0 : (0 : ℝ) ≤ l.val := Nat.cast_nonneg _
  have hl1 : (l.val : ℝ) ≤ 2 * (P : ℝ) - 1 := by
    have : l.val + 1 ≤ 2 * P := l.isLt
    have hcast : ((l.val + 1 : ℕ) : ℝ) ≤ ((2 * P : ℕ) : ℝ) := Nat.cast_le.mpr this
    push_cast at hcast
    linarith
  have habs : |(2 * (l.val : ℝ) + 1 - 2 * (P : ℝ)) / (2 * (P : ℝ) - 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
    constructor <;> linarith
  nlinarith [mul_pos (mul_pos two_pos Real.pi_pos) hν]

/-- Distinct indices yield distinct grid nodes when `P ≥ 1` and `ν_max > 0`. -/
theorem uniformGridNode_injective {P : ℕ} (hP : 1 ≤ P) {νMax : ℝ} (hν : 0 < νMax) :
    Function.Injective (uniformGridNode P νMax) := by
  intro l₁ l₂ h
  simp only [uniformGridNode_def, mul_eq_mul_right_iff, I_ne_zero, or_false, ofReal_inj] at h
  have hpre : 2 * Real.pi * νMax ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (ne_of_gt hν)
  have hdiv := mul_left_cancel₀ hpre h
  have hden : (2 * (P : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
    linarith
  have hcross := (div_eq_div_iff hden hden).mp hdiv
  have hnum := mul_right_cancel₀ hden hcross
  have hl : (l₁.val : ℝ) = (l₂.val : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective hl)

/-- Left interpolation nodes `μᵢ = ω_{2i-1}` (0-based index `2i`) in alternate splitting
(`Preprint.tex:386`). -/
noncomputable def leftNode (P : ℕ) (νMax : ℝ) (i : Fin P) : ℂ :=
  uniformGridNode P νMax ⟨2 * i.val, by omega⟩

/-- Right interpolation nodes `λⱼ = ω_{2j}` (0-based index `2j + 1`) in alternate splitting
(`Preprint.tex:386`). -/
noncomputable def rightNode (P : ℕ) (νMax : ℝ) (j : Fin P) : ℂ :=
  uniformGridNode P νMax ⟨2 * j.val + 1, by omega⟩

/-- Left and right nodes in alternate splitting are mutually disjoint (`Preprint.tex:386-389`). -/
theorem leftNode_ne_rightNode {P : ℕ} (hP : 1 ≤ P) {νMax : ℝ} (hν : 0 < νMax) (i j : Fin P) :
    leftNode P νMax i ≠ rightNode P νMax j := by
  intro h
  have hinj := uniformGridNode_injective hP hν h
  have hval := congrArg Fin.val hinj
  dsimp at hval
  omega

/-- Loewner matrix `\mathbb{L}_{ij} = (vᵢ - wⱼ) / (μᵢ - λⱼ)` (`Preprint.tex:394`), defined via
the canonical `Complex.loewnerMatrix`. -/
noncomputable def loewnerMat {P : ℕ} (μ v lam w : Fin P → ℂ) : Matrix (Fin P) (Fin P) ℂ :=
  Complex.loewnerMatrix μ v lam w

@[simp]
theorem loewnerMat_apply {P : ℕ} (μ v lam w : Fin P → ℂ) (i j : Fin P) :
    loewnerMat μ v lam w i j = (v i - w j) / (μ i - lam j) :=
  Complex.loewnerMatrix_apply μ v lam w i j

/-- Shifted Loewner matrix `\mathbb{M}_{ij} = (μᵢ vᵢ - λⱼ wⱼ) / (μᵢ - λⱼ)`
(`Preprint.tex:394`), expressed via `Complex.loewnerMatrix`. -/
noncomputable def shiftedLoewnerMat {P : ℕ} (μ v lam w : Fin P → ℂ) : Matrix (Fin P) (Fin P) ℂ :=
  Complex.loewnerMatrix μ (fun i ↦ μ i * v i) lam (fun j ↦ lam j * w j)

@[simp]
theorem shiftedLoewnerMat_apply {P : ℕ} (μ v lam w : Fin P → ℂ) (i j : Fin P) :
    shiftedLoewnerMat μ v lam w i j = (μ i * v i - lam j * w j) / (μ i - lam j) :=
  Complex.loewnerMatrix_apply μ (fun i ↦ μ i * v i) lam (fun j ↦ lam j * w j) i j

/-- Right Sylvester identity for the Loewner pencil: `\mathbb{M}_{ij} - λⱼ \mathbb{L}_{ij} = vᵢ`
whenever `μᵢ ≠ λⱼ`. -/
theorem shiftedLoewnerMat_sub_smul_right {P : ℕ} {μ lam : Fin P → ℂ}
    (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ) (i j : Fin P) :
    shiftedLoewnerMat μ v lam w i j - lam j * loewnerMat μ v lam w i j = v i := by
  rw [shiftedLoewnerMat_apply, loewnerMat_apply]
  have hne : μ i - lam j ≠ 0 := sub_ne_zero.mpr (hsep i j)
  field_simp [hne]
  ring

/-- Left Sylvester identity for the Loewner pencil: `\mathbb{M}_{ij} - μᵢ \mathbb{L}_{ij} = wⱼ`
whenever `μᵢ ≠ λⱼ`. -/
theorem shiftedLoewnerMat_sub_smul_left {P : ℕ} {μ lam : Fin P → ℂ}
    (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ) (i j : Fin P) :
    shiftedLoewnerMat μ v lam w i j - μ i * loewnerMat μ v lam w i j = w j := by
  rw [shiftedLoewnerMat_apply, loewnerMat_apply]
  have hne : μ i - lam j ≠ 0 := sub_ne_zero.mpr (hsep i j)
  field_simp [hne]
  ring

/-- Column-action form of the right Sylvester identity:
`(\mathbb{M} - λⱼ \mathbb{L}) eⱼ = \mathbb{V}`. -/
theorem shiftedLoewnerMat_sub_smul_mulVec_single {P : ℕ}
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ) (j : Fin P) :
    (shiftedLoewnerMat μ v lam w - lam j • loewnerMat μ v lam w).mulVec (Pi.single j 1) = v := by
  ext i
  simp only [mulVec_single, MulOpposite.op_one, one_smul]
  exact shiftedLoewnerMat_sub_smul_right hsep v w i j

/-- Row-action form of the left Sylvester identity:
`eᵢᵀ (\mathbb{M} - μᵢ \mathbb{L}) = \mathbb{W}`. -/
theorem vecMul_single_shiftedLoewnerMat_sub_smul {P : ℕ}
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ) (i : Fin P) :
    Pi.single i 1 ᵥ* (shiftedLoewnerMat μ v lam w - μ i • loewnerMat μ v lam w) = w := by
  ext j
  simp only [single_vecMul, one_smul]
  exact shiftedLoewnerMat_sub_smul_left hsep v w i j

/-- Reduced-order descriptor matrix `\mathbf{E} = -\mathbf{X}_r \mathbb{L} \mathbf{Y}_r`
(`Preprint.tex:409`). -/
def romE {P r : ℕ} (Xr : Matrix (Fin r) (Fin P) ℂ) (Yr : Matrix (Fin P) (Fin r) ℂ)
    (L : Matrix (Fin P) (Fin P) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  -(Xr * L * Yr)

/-- Reduced-order state matrix `\mathbf{A} = -\mathbf{X}_r \mathbb{M} \mathbf{Y}_r`
(`Preprint.tex:409`). -/
def romA {P r : ℕ} (Xr : Matrix (Fin r) (Fin P) ℂ) (Yr : Matrix (Fin P) (Fin r) ℂ)
    (M : Matrix (Fin P) (Fin P) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  -(Xr * M * Yr)

/-- Reduced-order input vector `\mathbf{B} = \mathbf{X}_r \mathbb{V}` (`Preprint.tex:409`). -/
def romB {P r : ℕ} (Xr : Matrix (Fin r) (Fin P) ℂ) (v : Fin P → ℂ) : Fin r → ℂ :=
  Xr.mulVec v

/-- Reduced-order output covector `\mathbf{C} = \mathbb{W} \mathbf{Y}_r` (`Preprint.tex:409`). -/
def romC {P r : ℕ} (Yr : Matrix (Fin P) (Fin r) ℂ) (w : Fin P → ℂ) : Fin r → ℂ :=
  w ᵥ* Yr

/-- Reduced-order transfer function `\tilde{H}(s) = \mathbf{C}(s\mathbf{E} - \mathbf{A})^{-1}`
`\mathbf{B}` (`Preprint.tex:410`). -/
@[expose] noncomputable def romTransferFunction {r : ℕ} (E A : Matrix (Fin r) (Fin r) ℂ)
    (B C : Fin r → ℂ) (s : ℂ) : ℂ :=
  dotProduct C ((s • E - A)⁻¹.mulVec B)

theorem romTransferFunction_def {r : ℕ} (E A : Matrix (Fin r) (Fin r) ℂ)
    (B C : Fin r → ℂ) (s : ℂ) :
    romTransferFunction E A B C s = dotProduct C ((s • E - A)⁻¹.mulVec B) :=
  rfl

/-- Right tangential/projected Loewner interpolation (`Preprint.tex:392, 408-410`): whenever the
right standard basis vector `eⱼ` lies in `range(\mathbf{Y}_r)` and `λⱼ \mathbf{E} - \mathbf{A}`
is nonsingular, `\tilde{H}(λⱼ) = wⱼ`. -/
theorem romTransferFunction_interp_right {P r : ℕ}
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ)
    (Xr : Matrix (Fin r) (Fin P) ℂ) (Yr : Matrix (Fin P) (Fin r) ℂ)
    {j : Fin P} {u : Fin r → ℂ} (hu : Yr.mulVec u = Pi.single j 1)
    (hdet : (lam j • romE Xr Yr (loewnerMat μ v lam w) -
      romA Xr Yr (shiftedLoewnerMat μ v lam w)).det ≠ 0) :
    romTransferFunction
      (romE Xr Yr (loewnerMat μ v lam w))
      (romA Xr Yr (shiftedLoewnerMat μ v lam w))
      (romB Xr v) (romC Yr w) (lam j) = w j := by
  let L := loewnerMat μ v lam w
  let M := shiftedLoewnerMat μ v lam w
  let E := romE Xr Yr L
  let A := romA Xr Yr M
  have hpencil : lam j • E - A = Xr * (M - lam j • L) * Yr := by
    simp only [E, A, romE, romA, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_neg, sub_neg_eq_add]
    abel
  have hmul : (lam j • E - A).mulVec u = romB Xr v := by
    rw [hpencil, ← mulVec_mulVec, ← mulVec_mulVec, hu,
      shiftedLoewnerMat_sub_smul_mulVec_single hsep]
    rfl
  have hinv : (lam j • E - A)⁻¹.mulVec (romB Xr v) = u := by
    rw [← hmul, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  rw [romTransferFunction_def, hinv, romC, ← dotProduct_mulVec, hu, dotProduct_single, mul_one]

/-- Left tangential/projected Loewner interpolation (`Preprint.tex:392, 408-410`): whenever the
left standard basis covector `eᵢᵀ` lies in `range(\mathbf{X}_rᵀ)` and
`μᵢ \mathbf{E} - \mathbf{A}` is nonsingular, `\tilde{H}(μᵢ) = vᵢ`. -/
theorem romTransferFunction_interp_left {P r : ℕ}
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ)
    (Xr : Matrix (Fin r) (Fin P) ℂ) (Yr : Matrix (Fin P) (Fin r) ℂ)
    {i : Fin P} {z : Fin r → ℂ} (hz : z ᵥ* Xr = Pi.single i 1)
    (hdet : (μ i • romE Xr Yr (loewnerMat μ v lam w) -
      romA Xr Yr (shiftedLoewnerMat μ v lam w)).det ≠ 0) :
    romTransferFunction
      (romE Xr Yr (loewnerMat μ v lam w))
      (romA Xr Yr (shiftedLoewnerMat μ v lam w))
      (romB Xr v) (romC Yr w) (μ i) = v i := by
  let L := loewnerMat μ v lam w
  let M := shiftedLoewnerMat μ v lam w
  let E := romE Xr Yr L
  let A := romA Xr Yr M
  have hpencil : μ i • E - A = Xr * (M - μ i • L) * Yr := by
    simp only [E, A, romE, romA, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_neg, sub_neg_eq_add]
    abel
  have hmul : z ᵥ* (μ i • E - A) = romC Yr w := by
    rw [hpencil, ← vecMul_vecMul, ← vecMul_vecMul, hz,
      vecMul_single_shiftedLoewnerMat_sub_smul hsep]
    rfl
  change dotProduct (romC Yr w) ((μ i • E - A)⁻¹.mulVec (romB Xr v)) = v i
  rw [← hmul, dotProduct_mulVec, vecMul_vecMul,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), vecMul_one, romB, dotProduct_mulVec,
    hz, single_dotProduct, one_mul]

/-- Full-order (`r = P`, `\mathbf{X}_r = \mathbf{Y}_r = I_P`) right interpolation:
`\tilde{H}(λⱼ) = wⱼ`. -/
theorem fullOrderLoewner_interp_right {P : ℕ}
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ) (j : Fin P)
    (hdet : (lam j • romE (1 : Matrix (Fin P) (Fin P) ℂ) 1 (loewnerMat μ v lam w) -
      romA 1 1 (shiftedLoewnerMat μ v lam w)).det ≠ 0) :
    romTransferFunction
      (romE (1 : Matrix (Fin P) (Fin P) ℂ) 1 (loewnerMat μ v lam w))
      (romA 1 1 (shiftedLoewnerMat μ v lam w))
      (romB 1 v) (romC 1 w) (lam j) = w j :=
  romTransferFunction_interp_right hsep v w 1 1 (u := Pi.single j 1) (one_mulVec _) hdet

/-- Full-order (`r = P`, `\mathbf{X}_r = \mathbf{Y}_r = I_P`) left interpolation:
`\tilde{H}(μᵢ) = vᵢ`. -/
theorem fullOrderLoewner_interp_left {P : ℕ}
    {μ lam : Fin P → ℂ} (hsep : ∀ i j, μ i ≠ lam j) (v w : Fin P → ℂ) (i : Fin P)
    (hdet : (μ i • romE (1 : Matrix (Fin P) (Fin P) ℂ) 1 (loewnerMat μ v lam w) -
      romA 1 1 (shiftedLoewnerMat μ v lam w)).det ≠ 0) :
    romTransferFunction
      (romE (1 : Matrix (Fin P) (Fin P) ℂ) 1 (loewnerMat μ v lam w))
      (romA 1 1 (shiftedLoewnerMat μ v lam w))
      (romB 1 v) (romC 1 w) (μ i) = v i :=
  romTransferFunction_interp_left hsep v w 1 1 (z := Pi.single i 1) (vecMul_one _) hdet

/-- Discrete maximal approximation error `E_{\max} = \max_k |H(ω_k) - \tilde{H}(ω_k)|`
(`Preprint.tex:428`) over a nonempty sampled frequency grid `ω : Fin N → ℂ`. -/
noncomputable def maxGridError {N : ℕ} (hN : 0 < N) (ω : Fin N → ℂ) (H Htilde : ℂ → ℂ) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun k ↦ ‖H (ω k) - Htilde (ω k)‖)

theorem maxGridError_nonneg {N : ℕ} (hN : 0 < N) (ω : Fin N → ℂ) (H Htilde : ℂ → ℂ) :
    0 ≤ maxGridError hN ω H Htilde :=
  le_trans (norm_nonneg _)
    (Finset.le_sup' (fun k ↦ ‖H (ω k) - Htilde (ω k)‖) (Finset.mem_univ ⟨0, hN⟩))

theorem norm_sub_le_maxGridError {N : ℕ} (hN : 0 < N) (ω : Fin N → ℂ) (H Htilde : ℂ → ℂ)
    (k : Fin N) :
    ‖H (ω k) - Htilde (ω k)‖ ≤ maxGridError hN ω H Htilde :=
  Finset.le_sup' (fun j ↦ ‖H (ω j) - Htilde (ω j)‖) (Finset.mem_univ k)

theorem maxGridError_eq_zero_of_eqOn {N : ℕ} (hN : 0 < N) (ω : Fin N → ℂ) (H Htilde : ℂ → ℂ)
    (hinterp : ∀ k, Htilde (ω k) = H (ω k)) :
    maxGridError hN ω H Htilde = 0 := by
  apply le_antisymm _ (maxGridError_nonneg hN ω H Htilde)
  exact Finset.sup'_le _ _ fun k _ ↦ by simp [hinterp k]

end Papers.arxiv_2607_15802

end
