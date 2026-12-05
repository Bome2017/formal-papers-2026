module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santosh Mohan Rajkumar, Dibyasri Barman,
   Kumar Vikram Singh, Debdipta Goswami, "On Data-Driven Koopman Representations of Nonlinear
   Delay Differential Equations", arXiv:2604.03086 (v2), https://arxiv.org/abs/2604.03086v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Interpolation.RadialKernel.WendlandC2
public import Papers.arxiv_2604_03086.HistorySpace

/-!
# Wendland $C^2$ Kernel, Collocation Invertibility, and RKHS Lipschitz Bounds on $\mathcal{Z}$

This module formalizes the kernel matrix $K_{\mathds{X}}$, the compactly supported $C^2$ Wendland
radial basis kernel $\mathrm{k}(\zeta_1, \zeta_2) = \Phi_{nM, 1}(\|\zeta_1 - \zeta_2\|)$
(Section II-D, Eqs. (9)–(10)), and the native RKHS regularity, Lipschitz, strict positive
definiteness, and collocation invertibility properties on the compact convex operational domain
$\mathcal{Z} \subset \mathbb{R}^{nM}$ (Section III) of `arXiv:2604.03086v2`:

1. **Kernel matrix and collocation compatibility**: `kernelMatrix`, symmetry `isSymm_kernelMatrix`,
   inverse symmetry `isSymm_inv_kernelMatrix`, identification `kernelMatrix_eq_collocationMatrix`
   with `RKHS.collocationMatrix`, and inverse collocation symmetry `isSymm_inv_collocationMatrix`.
2. **Wendland $C^2$ profile and kernel**: `wendlandDegree`, `wendlandPoly1`, and specializations
   `wendlandProfile1` and `wendlandKernel1` of `RadialBasis.wendlandC2Profile` and
   `RadialBasis.wendlandC2Kernel`, matching the paper's explicit Eq. (10) formula on $[0, \infty)$
   and linking the $\lfloor nM / 2 \rfloor = 1$ case to `Wendland.wendlandPhi31`.
3. **Domain dimension, $C^2$ regularity, and RKHS Lipschitz bounds**: `finrank_discretizedSpace`,
   `nontrivial_discretizedSpace`, `contDiff_wendlandKernel1`, `abs_wendlandKernel1_sub_le`,
   `wendlandKernelLipConst`, `abs_wendlandKernel1_sub_le_const`, `norm_kerFun_wendlandKernel1`,
   `norm_kerFun_sub_wendlandKernel1_le`, and explicit RKHS point evaluation and block-supremum
   Lipschitz estimates `abs_rkhs_apply_le_norm_wendlandKernel1` and
   `abs_rkhs_sub_le_wendlandKernel1` with constant `wendlandLipConst` (all proved under standard
   Lean axioms).
4. **Strict positive definiteness, collocation invertibility, and canonical RKHS**:
   `isStrictlyPosDefKernel_wendlandKernel1`, `posSemidef_wendlandKernel1`,
   `posDef_kernelMatrix_wendlandKernel1`, `isUnit_kernelMatrix_wendlandKernel1`,
   `kernelMatrix_mul_inv_wendlandKernel1`, `inv_mul_kernelMatrix_wendlandKernel1`,
   `posDef_collocationMatrix_wendlandKernel1`, `isUnit_collocationMatrix_wendlandKernel1`,
   `collocationMatrix_mul_inv_wendlandKernel1`, `inv_mul_collocationMatrix_wendlandKernel1`, and the
   canonical Kolmogorov native space `WendlandRKHS` with `wendlandRKHS_kernel` (via
   `RadialBasis.isStrictlyPosDefKernel_wendlandC2Kernel`).

## Main declarations

* `Papers.arxiv_2604_03086.kernelMatrix`, `Papers.arxiv_2604_03086.isSymm_kernelMatrix`,
  `Papers.arxiv_2604_03086.isSymm_inv_kernelMatrix`,
  `Papers.arxiv_2604_03086.kernelMatrix_eq_collocationMatrix`,
  `Papers.arxiv_2604_03086.isSymm_inv_collocationMatrix`
* `Papers.arxiv_2604_03086.wendlandDegree`, `Papers.arxiv_2604_03086.wendlandPoly1`,
  `Papers.arxiv_2604_03086.wendlandProfile1`,
  `Papers.arxiv_2604_03086.wendlandProfile1_eq_paper_formula`,
  `Papers.arxiv_2604_03086.wendlandKernel1`
* `Papers.arxiv_2604_03086.finrank_discretizedSpace`,
  `Papers.arxiv_2604_03086.nontrivial_discretizedSpace`
* `Papers.arxiv_2604_03086.contDiff_wendlandKernel1`,
  `Papers.arxiv_2604_03086.abs_wendlandKernel1_sub_le`,
  `Papers.arxiv_2604_03086.wendlandKernelLipConst`,
  `Papers.arxiv_2604_03086.wendlandKernelLipConst_pos`,
  `Papers.arxiv_2604_03086.abs_wendlandKernel1_sub_le_const`,
  `Papers.arxiv_2604_03086.norm_kerFun_wendlandKernel1`,
  `Papers.arxiv_2604_03086.norm_kerFun_sub_wendlandKernel1_le`,
  `Papers.arxiv_2604_03086.wendlandLipConst`,
  `Papers.arxiv_2604_03086.abs_rkhs_apply_le_norm_wendlandKernel1`,
  `Papers.arxiv_2604_03086.abs_rkhs_sub_le_wendlandKernel1`
* `Papers.arxiv_2604_03086.isStrictlyPosDefKernel_wendlandKernel1`,
  `Papers.arxiv_2604_03086.posSemidef_wendlandKernel1`,
  `Papers.arxiv_2604_03086.posDef_kernelMatrix_wendlandKernel1`,
  `Papers.arxiv_2604_03086.isUnit_kernelMatrix_wendlandKernel1`,
  `Papers.arxiv_2604_03086.kernelMatrix_mul_inv_wendlandKernel1`,
  `Papers.arxiv_2604_03086.inv_mul_kernelMatrix_wendlandKernel1`,
  `Papers.arxiv_2604_03086.posDef_collocationMatrix_wendlandKernel1`,
  `Papers.arxiv_2604_03086.isUnit_collocationMatrix_wendlandKernel1`,
  `Papers.arxiv_2604_03086.collocationMatrix_mul_inv_wendlandKernel1`,
  `Papers.arxiv_2604_03086.inv_mul_collocationMatrix_wendlandKernel1`,
  `Papers.arxiv_2604_03086.WendlandRKHS`, `Papers.arxiv_2604_03086.wendlandRKHS_kernel`

## Source correspondence

* Section II-D, Eq. (9) ($K_{\mathds{X}}$, `main.tex:610–617`): `kernelMatrix`,
  `isSymm_kernelMatrix`, `isSymm_inv_kernelMatrix`, `kernelMatrix_eq_collocationMatrix`,
  `isSymm_inv_collocationMatrix`.
* Section II-D, Eq. (10) ($\Phi_{nM, 1}$, `main.tex:621–627`): `wendlandDegree`, `wendlandPoly1`,
  `wendlandProfile1`, `wendlandProfile1_eq_paper_formula`, `wendlandKernel1`,
  `contDiff_wendlandKernel1`, `isStrictlyPosDefKernel_wendlandKernel1`,
  `isUnit_kernelMatrix_wendlandKernel1`, `kernelMatrix_mul_inv_wendlandKernel1`,
  `inv_mul_kernelMatrix_wendlandKernel1`.
* Section III (`main.tex:761–910`): `wendlandLipConst`, `abs_rkhs_apply_le_norm_wendlandKernel1`,
  `abs_rkhs_sub_le_wendlandKernel1`, `collocationMatrix_mul_inv_wendlandKernel1`, `WendlandRKHS`.
* Appendix, Proof of Theorem 1 (`main.tex:1471–1477`): `wendlandKernelLipConst`,
  `wendlandKernelLipConst_def`, `wendlandKernelLipConst_pos`, `abs_wendlandKernel1_sub_le`,
  `abs_wendlandKernel1_sub_le_const`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_03086

open Set Function PaperLib
open scoped InnerProductSpace

/-! ### 1. Kernel Matrix $K_{\mathds{X}}$ and Collocation Compatibility -/

/-- The kernel matrix $K_{\mathds{X}} \in \mathbb{R}^{p \times p}$ with $(i, j)$-entry
$\mathrm{k}(z_j, z_i)$ (Section II-D, Eq. (9), `main.tex:610–617`). -/
def kernelMatrix {M n p : ℕ} (k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ)
    (zCenter : Fin p → DiscretizedSpace M n) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ k (zCenter j) (zCenter i)

/-- Definitional unfolding of `kernelMatrix`. -/
theorem kernelMatrix_def {M n p : ℕ} (k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ)
    (zCenter : Fin p → DiscretizedSpace M n) :
    kernelMatrix k zCenter = fun i j ↦ k (zCenter j) (zCenter i) := by
  rfl

/-- Entrywise evaluation of `kernelMatrix`. -/
@[simp, grind =]
theorem kernelMatrix_apply {M n p : ℕ} (k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ)
    (zCenter : Fin p → DiscretizedSpace M n) (i j : Fin p) :
    kernelMatrix k zCenter i j = k (zCenter j) (zCenter i) := by
  rfl

/-- If the kernel $\mathrm{k}$ is symmetric, then $K_{\mathds{X}}$ is a symmetric matrix. -/
theorem isSymm_kernelMatrix {M n p : ℕ} {k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ}
    (hk : ∀ x y, k x y = k y x) (zCenter : Fin p → DiscretizedSpace M n) :
    (kernelMatrix k zCenter).IsSymm := by
  ext i j
  simp [kernelMatrix_apply, hk]

/-- If the kernel $\mathrm{k}$ is symmetric, then the nonsingular inverse $K_{\mathds{X}}^{-1}$ is
symmetric (`main.tex:610–617`). -/
theorem isSymm_inv_kernelMatrix {M n p : ℕ} {k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ}
    (hk : ∀ x y, k x y = k y x) (zCenter : Fin p → DiscretizedSpace M n) :
    (kernelMatrix k zCenter)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_kernelMatrix hk zCenter).eq]

/-- For a symmetric reproducing kernel $\mathrm{k}$ matching an RKHS `H`, `kernelMatrix k zCenter`
coincides with `RKHS.collocationMatrix H zCenter`. -/
theorem kernelMatrix_eq_collocationMatrix {M n p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    {k : DiscretizedSpace M n → DiscretizedSpace M n → ℝ}
    (hH : ∀ x y, RKHS.kernel H x y 1 = k x y) (hk : ∀ x y, k x y = k y x)
    (zCenter : Fin p → DiscretizedSpace M n) :
    kernelMatrix k zCenter = RKHS.collocationMatrix H zCenter := by
  ext i j
  rw [kernelMatrix_apply, RKHS.collocationMatrix_apply, hH, hk]

/-- The nonsingular inverse of `RKHS.collocationMatrix H zCenter` is symmetric. -/
theorem isSymm_inv_collocationMatrix {M n p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (zCenter : Fin p → DiscretizedSpace M n) :
    (RKHS.collocationMatrix H zCenter)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv,
    (RKHS.isSymm_collocationMatrix H zCenter).eq]

/-! ### 2. Wendland $C^2$ Radial Profile $\Phi_{nM, 1}$ and Kernel $\mathrm{k}$ -/

/-- The Wendland polynomial degree parameter
$\mathfrak{d} = \lfloor nM / 2 \rfloor + 3s + 1$. -/
def wendlandDegree (n M s : ℕ) : ℕ :=
  (n * M) / 2 + 3 * s + 1

/-- Definitional unfolding of `wendlandDegree`. -/
theorem wendlandDegree_def (n M s : ℕ) :
    wendlandDegree n M s = (n * M) / 2 + 3 * s + 1 := by
  rfl

/-- For smoothness parameter $s = 1$, the Wendland degree parameter equals
$\mathfrak{d} = \lfloor nM / 2 \rfloor + 4$. -/
@[simp, grind =]
theorem wendlandDegree_one (n M : ℕ) :
    wendlandDegree n M 1 = (n * M) / 2 + 4 := by
  rfl

/-- The univariate Wendland polynomial
$P_{\mathfrak{d}, 1}(r) = (1 - r)^{\mathfrak{d} - 1}[(\mathfrak{d} - 1) r + 1]$ for smoothness
degree $s = 1$. -/
def wendlandPoly1 (d : ℕ) (r : ℝ) : ℝ :=
  (1 - r) ^ (d - 1) * (((d : ℝ) - 1) * r + 1)

/-- Definitional unfolding of `wendlandPoly1`. -/
theorem wendlandPoly1_def (d : ℕ) (r : ℝ) :
    wendlandPoly1 d r = (1 - r) ^ (d - 1) * (((d : ℝ) - 1) * r + 1) := by
  rfl

/-- At the origin $r = 0$, the univariate Wendland polynomial evaluates to $1$. -/
@[simp, grind =]
theorem wendlandPoly1_zero (d : ℕ) : wendlandPoly1 d 0 = 1 := by
  simp [wendlandPoly1_def]

/-- The compactly supported $C^2$ Wendland radial profile $\Phi_{nM, 1} : \mathbb{R} \to \mathbb{R}$
for $s = 1$, specialized from `RadialBasis.wendlandC2Profile` with exponent
$\ell = \lfloor nM / 2 \rfloor + 3 = \mathfrak{d} - 1$ (Section II-D, Eq. (10),
`main.tex:621–627`). -/
noncomputable abbrev wendlandProfile1 (n M : ℕ) (r : ℝ) : ℝ :=
  RadialBasis.wendlandC2Profile ((n * M) / 2 + 3) r

/-- For $r \ge 0$, `wendlandProfile1 n M r` coincides with the paper's explicit Eq. (10) formula
$(1 - r)_+^{\mathfrak{d} - 1}[(\mathfrak{d} - 1)r + 1]$ with
$\mathfrak{d} = \lfloor nM / 2 \rfloor + 4$ (`main.tex:621–627`). -/
theorem wendlandProfile1_eq_paper_formula (n M : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    wendlandProfile1 n M r =
      max (1 - r) 0 ^ (wendlandDegree n M 1 - 1) *
        (((wendlandDegree n M 1 : ℝ) - 1) * r + 1) := by
  change RadialBasis.wendlandC2Profile ((n * M) / 2 + 3) r = _
  rw [RadialBasis.wendlandC2Profile_def, Wendland.wendlandTruncPow_def, abs_of_nonneg hr,
    wendlandDegree_one]
  have hsub : (n * M) / 2 + 4 - 1 = (n * M) / 2 + 3 := by omega
  have hcast : (((n * M) / 2 + 4 : ℕ) : ℝ) - 1 = (((n * M) / 2 + 3 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hsub, hcast]

/-- On $[0, 1]$, $\Phi_{nM, 1}(r)$ coincides with the polynomial $P_{\mathfrak{d}, 1}(r)$. -/
theorem wendlandProfile1_of_le_one (n M : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    wendlandProfile1 n M r = wendlandPoly1 (wendlandDegree n M 1) r := by
  rw [wendlandProfile1_eq_paper_formula n M hr0, wendlandPoly1_def,
    max_eq_left (sub_nonneg.mpr hr1)]

/-- For $r \ge 1$, $\Phi_{nM, 1}(r) = 0$. -/
@[simp, grind =]
theorem wendlandProfile1_of_one_le (n M : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    wendlandProfile1 n M r = 0 := by
  have hne : NeZero ((n * M) / 2 + 3) := ⟨by omega⟩
  have habs : 1 ≤ |r| := hr.trans (le_abs_self r)
  exact RadialBasis.wendlandC2Profile_of_one_le ((n * M) / 2 + 3) habs

/-- At the origin $r = 0$, $\Phi_{nM, 1}(0) = 1$. -/
@[grind =]
theorem wendlandProfile1_zero (n M : ℕ) : wendlandProfile1 n M 0 = 1 :=
  RadialBasis.wendlandC2Profile_zero ((n * M) / 2 + 3)

/-- Everywhere on $\mathbb{R}$, $\Phi_{nM, 1}(r) \ge 0$. -/
theorem wendlandProfile1_nonneg (n M : ℕ) (r : ℝ) :
    0 ≤ wendlandProfile1 n M r :=
  RadialBasis.wendlandC2Profile_nonneg ((n * M) / 2 + 3) r

/-- When $\lfloor nM / 2 \rfloor = 1$ (so $\mathfrak{d} = 5$, i.e., $nM \in \{2, 3\}$) and
$r \ge 0$, $\Phi_{nM, 1}(r) = 20\,\phi_{3, 1}(r)$ in terms of `Wendland.wendlandPhi31`. -/
theorem wendlandProfile1_eq_twenty_mul_wendlandPhi31 {n M : ℕ} (h : (n * M) / 2 = 1)
    {r : ℝ} (hr : 0 ≤ r) :
    wendlandProfile1 n M r = 20 * Wendland.wendlandPhi31 r := by
  change RadialBasis.wendlandC2Profile ((n * M) / 2 + 3) r = 20 * Wendland.wendlandPhi31 r
  rw [h, show (1 : ℕ) + 3 = 4 by norm_num,
    RadialBasis.wendlandC2Profile_eq_twenty_mul_wendlandPhi31, abs_of_nonneg hr]

/-- The translation-invariant $C^2$ Wendland kernel
$\mathrm{k}(\zeta_1, \zeta_2) := \Phi_{nM, 1}(\|\zeta_1 - \zeta_2\|)$ on $\mathbb{R}^{nM}$,
specialized from `RadialBasis.wendlandC2Kernel (n * M)` (Section II-D, `main.tex:627`). -/
noncomputable abbrev wendlandKernel1 (M n : ℕ) :
    DiscretizedSpace M n → DiscretizedSpace M n → ℝ :=
  RadialBasis.wendlandC2Kernel (n * M)

/-- Evaluation of `wendlandKernel1` in terms of `wendlandProfile1`. -/
theorem wendlandKernel1_eq_profile (M n : ℕ) (ζ₁ ζ₂ : DiscretizedSpace M n) :
    wendlandKernel1 M n ζ₁ ζ₂ = wendlandProfile1 n M ‖ζ₁ - ζ₂‖ :=
  RadialBasis.wendlandC2Kernel_def (n * M) ζ₁ ζ₂

/-- Symmetry of the Wendland kernel
$\mathrm{k}(\zeta_1, \zeta_2) = \mathrm{k}(\zeta_2, \zeta_1)$. -/
theorem wendlandKernel1_comm (M n : ℕ) (ζ₁ ζ₂ : DiscretizedSpace M n) :
    wendlandKernel1 M n ζ₁ ζ₂ = wendlandKernel1 M n ζ₂ ζ₁ :=
  RadialBasis.wendlandC2Kernel_symm (n * M) ζ₁ ζ₂

/-- Diagonal normalization $\mathrm{k}(\zeta, \zeta) = 1$. -/
@[grind =]
theorem wendlandKernel1_self (M n : ℕ) (ζ : DiscretizedSpace M n) :
    wendlandKernel1 M n ζ ζ = 1 :=
  RadialBasis.wendlandC2Kernel_self (n * M) ζ

/-- Compact support of the Wendland kernel: $\mathrm{k}(\zeta_1, \zeta_2) = 0$ whenever
$\|\zeta_1 - \zeta_2\| \ge 1$. -/
theorem wendlandKernel1_eq_zero_of_one_le_norm_sub (M n : ℕ) {ζ₁ ζ₂ : DiscretizedSpace M n}
    (h : 1 ≤ ‖ζ₁ - ζ₂‖) :
    wendlandKernel1 M n ζ₁ ζ₂ = 0 :=
  RadialBasis.wendlandC2Kernel_eq_zero_of_one_le (n * M) h

/-! ### 3. Domain Dimension and Nontriviality Helpers -/

/-- The real vector space dimension of `DiscretizedSpace M n` equals $nM$. -/
theorem finrank_discretizedSpace (M n : ℕ) :
    Module.finrank ℝ (DiscretizedSpace M n) = n * M := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

/-- `DiscretizedSpace M n` is nontrivial whenever $M \ge 1$ and $n \ge 1$. -/
theorem nontrivial_discretizedSpace {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) :
    Nontrivial (DiscretizedSpace M n) := by
  let idx : Fin M × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  refine ⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun h ↦ ?_⟩
  have hval := congrArg (fun z : DiscretizedSpace M n ↦ z idx) h
  simp at hval

/-! ### 4. $C^2$ Regularity, Kernel Lipschitz Bounds, and Native RKHS Estimates -/

/-- The uncurried Wendland kernel
$\mathrm{k} : \mathbb{R}^{nM} \times \mathbb{R}^{nM} \to \mathbb{R}$ is $C^2$ smooth (proved
under standard Lean axioms). -/
theorem contDiff_wendlandKernel1 (M n : ℕ) :
    ContDiff ℝ 2 (Function.uncurry (wendlandKernel1 M n)) :=
  RadialBasis.contDiff_wendlandC2Kernel (V := DiscretizedSpace M n) (n * M)

/-- Global Lipschitz bound for `wendlandKernel1 M n` in its second argument
(Theorem 1, `main.tex:1471–1477`, proved under standard Lean axioms). -/
theorem abs_wendlandKernel1_sub_le (M n : ℕ) (x y₁ y₂ : DiscretizedSpace M n) :
    |wendlandKernel1 M n x y₁ - wendlandKernel1 M n x y₂| ≤
      (((n * M) / 2 + 3 : ℕ) : ℝ) * ((((n * M) / 2 + 3 : ℕ) : ℝ) + 1) * ‖y₁ - y₂‖ :=
  RadialBasis.abs_wendlandC2Kernel_sub_le (n * M) x y₁ y₂

/-- Explicit global kernel Lipschitz constant $L_{\mathrm{k}}(M, n) := \ell_d(\ell_d + 1)$ for
`wendlandKernel1 M n`, where $\ell_d = \lfloor nM / 2 \rfloor + 3$ (Theorem 1,
`main.tex:1471–1477`). -/
def wendlandKernelLipConst (M n : ℕ) : ℝ :=
  (((n * M) / 2 + 3 : ℕ) : ℝ) * ((((n * M) / 2 + 3 : ℕ) : ℝ) + 1)

/-- Definitional unfolding of `wendlandKernelLipConst`. -/
theorem wendlandKernelLipConst_def (M n : ℕ) :
    wendlandKernelLipConst M n =
      (((n * M) / 2 + 3 : ℕ) : ℝ) * ((((n * M) / 2 + 3 : ℕ) : ℝ) + 1) := by
  rfl

/-- The Wendland kernel Lipschitz constant `wendlandKernelLipConst M n` is strictly positive
(Theorem 1, `main.tex:1471–1477`). -/
theorem wendlandKernelLipConst_pos (M n : ℕ) :
    0 < wendlandKernelLipConst M n := by
  rw [wendlandKernelLipConst_def]
  have hℓ : (0 : ℝ) < (((n * M) / 2 + 3 : ℕ) : ℝ) := by positivity
  exact mul_pos hℓ (by linarith)

/-- Global Lipschitz bound for `wendlandKernel1 M n` in terms of `wendlandKernelLipConst M n`
(Theorem 1, `main.tex:1471–1477`, proved under standard Lean axioms). -/
theorem abs_wendlandKernel1_sub_le_const (M n : ℕ) (x y₁ y₂ : DiscretizedSpace M n) :
    |wendlandKernel1 M n x y₁ - wendlandKernel1 M n x y₂| ≤
      wendlandKernelLipConst M n * ‖y₁ - y₂‖ := by
  rw [wendlandKernelLipConst_def]
  exact abs_wendlandKernel1_sub_le M n x y₁ y₂

/-- Every RKHS kernel section $k_x$ of `wendlandKernel1 M n` has unit Hilbert norm
(Section III, `main.tex:761–910`, proved under standard Lean axioms). -/
theorem norm_kerFun_wendlandKernel1 {M n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : ∀ x y, RKHS.kernel H x y 1 = wendlandKernel1 M n x y)
    (x : DiscretizedSpace M n) :
    ‖RKHS.kerFun H x 1‖ = 1 :=
  RadialBasis.norm_kerFun_wendlandC2Kernel hK x

/-- Quantitative Lipschitz continuity of the RKHS feature map $x \mapsto k_x$ for
`wendlandKernel1 M n` (Section III, `main.tex:761–910`, proved under standard Lean axioms). -/
theorem norm_kerFun_sub_wendlandKernel1_le {M n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : ∀ x y, RKHS.kernel H x y 1 = wendlandKernel1 M n x y)
    (x y : DiscretizedSpace M n) :
    ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ≤
      Real.sqrt ((((n * M) / 2 + 3 : ℕ) : ℝ) * ((((n * M) / 2 + 3 : ℕ) : ℝ) + 1)) * ‖x - y‖ :=
  RadialBasis.norm_kerFun_sub_wendlandC2Kernel_le hK x y

/-- Explicit block-supremum Lipschitz constant for functions in the native RKHS of
`wendlandKernel1 M n`:
$L_{\mathrm{k}}(M, n) := \sqrt{\ell_d(\ell_d + 1)}\,\sqrt{M}$ where
$\ell_d = \lfloor nM / 2 \rfloor + 3$ (Section III, `main.tex:761–910`). -/
noncomputable def wendlandLipConst (M n : ℕ) : ℝ :=
  Real.sqrt ((((n * M) / 2 + 3 : ℕ) : ℝ) * ((((n * M) / 2 + 3 : ℕ) : ℝ) + 1)) * Real.sqrt M

/-- Definitional unfolding of `wendlandLipConst`. -/
theorem wendlandLipConst_def (M n : ℕ) :
    wendlandLipConst M n =
      Real.sqrt ((((n * M) / 2 + 3 : ℕ) : ℝ) * ((((n * M) / 2 + 3 : ℕ) : ℝ) + 1)) *
        Real.sqrt M := by
  rfl

/-- For $M \ge 1$, the RKHS Lipschitz constant `wendlandLipConst M n` is strictly positive. -/
theorem wendlandLipConst_pos {M n : ℕ} (hM : 1 ≤ M) :
    0 < wendlandLipConst M n := by
  rw [wendlandLipConst_def]
  have hℓ : (0 : ℝ) < (((n * M) / 2 + 3 : ℕ) : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hMpos)

/-- Every function $f$ in the native RKHS of `wendlandKernel1 M n` satisfies the uniform pointwise
bound $|f(\zeta)| \le \|f\|_{\mathcal{H}}$ (Section III, `main.tex:761–910`, proved under standard
Lean axioms). -/
theorem abs_rkhs_apply_le_norm_wendlandKernel1 {M n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : ∀ x y, RKHS.kernel H x y 1 = wendlandKernel1 M n x y)
    (f : H) (ζ : DiscretizedSpace M n) :
    |f ζ| ≤ ‖f‖ := by
  have heval : f ζ = ⟪RKHS.kerFun H ζ 1, f⟫_ℝ := by
    simp
  rw [heval]
  calc |⟪RKHS.kerFun H ζ 1, f⟫_ℝ|
      ≤ ‖RKHS.kerFun H ζ 1‖ * ‖f‖ := abs_real_inner_le_norm _ _
    _ = 1 * ‖f‖ := by rw [norm_kerFun_wendlandKernel1 hK ζ]
    _ = ‖f‖ := one_mul _

/-- Every function $f$ in the native RKHS of `wendlandKernel1 M n` is globally Lipschitz with
respect to `blockSupNorm`, with constant `wendlandLipConst M n * ‖f‖` (Section III,
`main.tex:761–910`, proved under standard Lean axioms). -/
theorem abs_rkhs_sub_le_wendlandKernel1 {M n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : ∀ x y, RKHS.kernel H x y 1 = wendlandKernel1 M n x y)
    (f : H) (ζ₁ ζ₂ : DiscretizedSpace M n) :
    |f ζ₁ - f ζ₂| ≤ wendlandLipConst M n * ‖f‖ * blockSupNorm (ζ₁ - ζ₂) := by
  have heval : f ζ₁ - f ζ₂ = ⟪RKHS.kerFun H ζ₁ 1 - RKHS.kerFun H ζ₂ 1, f⟫_ℝ := by
    rw [inner_sub_left]
    simp
  let c : ℝ := Real.sqrt ((((n * M) / 2 + 3 : ℕ) : ℝ) * ((((n * M) / 2 + 3 : ℕ) : ℝ) + 1))
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  rw [heval]
  calc |⟪RKHS.kerFun H ζ₁ 1 - RKHS.kerFun H ζ₂ 1, f⟫_ℝ|
      ≤ ‖RKHS.kerFun H ζ₁ 1 - RKHS.kerFun H ζ₂ 1‖ * ‖f‖ := abs_real_inner_le_norm _ _
    _ ≤ (c * ‖ζ₁ - ζ₂‖) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (norm_kerFun_sub_wendlandKernel1_le hK ζ₁ ζ₂) (norm_nonneg f)
    _ ≤ (c * (Real.sqrt M * blockSupNorm (ζ₁ - ζ₂))) * ‖f‖ := by
        gcongr
        exact norm_le_sqrt_mul_blockSupNorm (ζ₁ - ζ₂)
    _ = wendlandLipConst M n * ‖f‖ * blockSupNorm (ζ₁ - ζ₂) := by
        rw [wendlandLipConst_def]
        dsimp [c]
        ring

/-! ### 5. Strict Positive Definiteness, Collocation Invertibility, and Canonical RKHS -/

/-- For $M \ge 1$ and $n \ge 1$, the $C^2$ Wendland kernel `wendlandKernel1 M n` is strictly
positive definite on `DiscretizedSpace M n`. -/
theorem isStrictlyPosDefKernel_wendlandKernel1 {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) :
    Matrix.IsStrictlyPosDefKernel (wendlandKernel1 M n) := by
  have : NeZero (n * M) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  exact RadialBasis.isStrictlyPosDefKernel_wendlandC2Kernel (n * M)
    (E := DiscretizedSpace M n) (finrank_discretizedSpace M n).le

/-- For $M \ge 1$ and $n \ge 1$, the $C^2$ Wendland kernel `wendlandKernel1 M n` is positive
semidefinite on `DiscretizedSpace M n`. -/
theorem posSemidef_wendlandKernel1 {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) :
    Matrix.PosSemidef (wendlandKernel1 M n) :=
  (isStrictlyPosDefKernel_wendlandKernel1 hM hn).posSemidef

/-- For pairwise distinct centers $z_1, \dots, z_p \in \mathbb{R}^{nM}$, the kernel matrix
$K_{\mathds{X}} = \mathrm{kernelMatrix}\ (\mathrm{wendlandKernel1}\ M\ n)\ \mathds{X}$ is
strictly positive definite (`main.tex:610–617, 621–627`). -/
theorem posDef_kernelMatrix_wendlandKernel1 {M n p : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    {zCenter : Fin p → DiscretizedSpace M n} (hz : Function.Injective zCenter) :
    (kernelMatrix (wendlandKernel1 M n) zCenter).PosDef := by
  have hmat : kernelMatrix (wendlandKernel1 M n) zCenter =
      Matrix.of (fun i j ↦ wendlandKernel1 M n (zCenter i) (zCenter j)) := by
    ext i j
    rw [kernelMatrix_apply, Matrix.of_apply, wendlandKernel1_comm]
  rw [hmat]
  exact (isStrictlyPosDefKernel_wendlandKernel1 hM hn).posDef_of_injective hz

/-- For pairwise distinct centers $z_1, \dots, z_p \in \mathbb{R}^{nM}$,
`kernelMatrix (wendlandKernel1 M n) zCenter` is invertible (`main.tex:610–617`). -/
theorem isUnit_kernelMatrix_wendlandKernel1 {M n p : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    {zCenter : Fin p → DiscretizedSpace M n} (hz : Function.Injective zCenter) :
    IsUnit (kernelMatrix (wendlandKernel1 M n) zCenter) :=
  (posDef_kernelMatrix_wendlandKernel1 hM hn hz).isUnit

/-- Right inverse identity $K_{\mathds{X}} K_{\mathds{X}}^{-1} = I_p$ for
`kernelMatrix (wendlandKernel1 M n) zCenter` at pairwise distinct centers
(`main.tex:610–617`). -/
theorem kernelMatrix_mul_inv_wendlandKernel1 {M n p : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    {zCenter : Fin p → DiscretizedSpace M n} (hz : Function.Injective zCenter) :
    kernelMatrix (wendlandKernel1 M n) zCenter *
      (kernelMatrix (wendlandKernel1 M n) zCenter)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_kernelMatrix_wendlandKernel1 hM hn hz))

/-- Left inverse identity $K_{\mathds{X}}^{-1} K_{\mathds{X}} = I_p$ for
`kernelMatrix (wendlandKernel1 M n) zCenter` at pairwise distinct centers
(`main.tex:610–617`). -/
theorem inv_mul_kernelMatrix_wendlandKernel1 {M n p : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    {zCenter : Fin p → DiscretizedSpace M n} (hz : Function.Injective zCenter) :
    (kernelMatrix (wendlandKernel1 M n) zCenter)⁻¹ *
      kernelMatrix (wendlandKernel1 M n) zCenter = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_kernelMatrix_wendlandKernel1 hM hn hz))

/-- For pairwise distinct centers $z_1, \dots, z_p \in \mathbb{R}^{nM}$, the collocation matrix
`RKHS.collocationMatrix H zCenter` of a Wendland $C^2$ RKHS is strictly positive definite. -/
theorem posDef_collocationMatrix_wendlandKernel1 {M n p : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : ∀ x y, RKHS.kernel H x y 1 = wendlandKernel1 M n x y)
    {zCenter : Fin p → DiscretizedSpace M n} (hz : Function.Injective zCenter) :
    (RKHS.collocationMatrix H zCenter).PosDef := by
  have hspd : Matrix.IsStrictlyPosDefKernel (fun a b : DiscretizedSpace M n ↦
      RKHS.kernel H a b 1) := by
    simpa only [hK] using isStrictlyPosDefKernel_wendlandKernel1 hM hn
  exact RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel H hspd hz

/-- For pairwise distinct centers, `RKHS.collocationMatrix H zCenter` is invertible. -/
theorem isUnit_collocationMatrix_wendlandKernel1 {M n p : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : ∀ x y, RKHS.kernel H x y 1 = wendlandKernel1 M n x y)
    {zCenter : Fin p → DiscretizedSpace M n} (hz : Function.Injective zCenter) :
    IsUnit (RKHS.collocationMatrix H zCenter) :=
  (posDef_collocationMatrix_wendlandKernel1 hM hn hK hz).isUnit

/-- Right inverse identity $K_{\mathds{X}} K_{\mathds{X}}^{-1} = I_p$ for the collocation matrix
of `wendlandKernel1 M n` at pairwise distinct centers. -/
theorem collocationMatrix_mul_inv_wendlandKernel1 {M n p : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : ∀ x y, RKHS.kernel H x y 1 = wendlandKernel1 M n x y)
    {zCenter : Fin p → DiscretizedSpace M n} (hz : Function.Injective zCenter) :
    RKHS.collocationMatrix H zCenter * (RKHS.collocationMatrix H zCenter)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_collocationMatrix_wendlandKernel1 hM hn hK hz))

/-- Left inverse identity $K_{\mathds{X}}^{-1} K_{\mathds{X}} = I_p$ for the collocation matrix
of `wendlandKernel1 M n` at pairwise distinct centers. -/
theorem inv_mul_collocationMatrix_wendlandKernel1 {M n p : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (DiscretizedSpace M n) ℝ]
    (hK : ∀ x y, RKHS.kernel H x y 1 = wendlandKernel1 M n x y)
    {zCenter : Fin p → DiscretizedSpace M n} (hz : Function.Injective zCenter) :
    (RKHS.collocationMatrix H zCenter)⁻¹ * RKHS.collocationMatrix H zCenter = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_collocationMatrix_wendlandKernel1 hM hn hK hz))

/-- The canonical Kolmogorov native reproducing kernel Hilbert space associated with
`wendlandKernel1 M n` for $M \ge 1$ and $n \ge 1$ (Section III, `main.tex:761–910`). -/
noncomputable abbrev WendlandRKHS (M n : ℕ) (hM : 1 ≤ M) (hn : 1 ≤ n) : Type :=
  (posSemidef_wendlandKernel1 hM hn).KolmogorovSpace

/-- Scoped `RKHS` structure on the canonical native space `WendlandRKHS M n hM hn`. -/
noncomputable scoped instance instRKHSWendlandRKHS {M n : ℕ} {hM : 1 ≤ M} {hn : 1 ≤ n} :
    RKHS ℝ (WendlandRKHS M n hM hn) (DiscretizedSpace M n) ℝ :=
  (posSemidef_wendlandKernel1 hM hn).rkhs

/-- The reproducing kernel of the canonical native space `WendlandRKHS M n hM hn` recovers
`wendlandKernel1 M n`. -/
theorem wendlandRKHS_kernel {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    (x y : DiscretizedSpace M n) :
    RKHS.kernel (WendlandRKHS M n hM hn) x y 1 = wendlandKernel1 M n x y :=
  (posSemidef_wendlandKernel1 hM hn).rkhs_kernel_one x y

end Papers.arxiv_2604_03086
