module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Griffiths, Shuhei Mano, "A Class of
   Gaussian Fields on $\mathbb{Z}_q^d$", arXiv:2602.19469, https://arxiv.org/abs/2602.19469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2602_19469.CirculantWalk
public import Papers.arxiv_2602_19469.CountSpaceWalk
public import Papers.arxiv_2602_19469.DeFinettiWalk
public import Papers.arxiv_2602_19469.GaussianFreeFields
public import Papers.arxiv_2602_19469.KilledGreenFunction
public import Papers.arxiv_2602_19469.MultivariateKrawtchouk
public import Papers.arxiv_2602_19469.RealGaussianFields
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Field Hamiltonians, Real Hartley Diagonalization, and Exact Partition Functions

Formalizes Section 4.6 (`\label{Hamiltonian:00}`, `GaussianCircle21SPARevision.tex:1692-1768`)
of Robert Griffiths and Shuhei Mano, *A Class of Gaussian Fields on $\mathbb{Z}_q^d$*,
`arXiv:2602.19469v2`, under standard Lean axioms.

## Main declarations

- `greenInvMatrix`, `quadraticForm_identity`, `quadraticForm_identity_smul`,
  `greenInvMatrix_mul_killedGreenMatrix`, `killedGreenMatrix_mul_greenInvMatrix`,
  `greenInvMatrix_eigenvector`, `killedGreenMatrix_eigenvector`,
  `greenInvMatrix_hartley_decomp`, `greenInvMatrix_hartley_eigenvector`,
  `killedGreenMatrix_hartley_eigenvector`: inverse killed Green matrix
  $G^{(-1)}(\alpha) = I - \alpha P$, structural quadratic-form identity, and complex/real-Hartley
  factorization and eigenvector identities.
- `scaledSpectralField`, `scaledSpectralField_eq`, `cov_scaledSpectralField`,
  `cov_scaledSpectralField_eq_mul_killedGreen`, `scaledHartleyField`,
  `mul_realHartleyGaussianField_eq_scaledHartleyField`: scaled complex and real Hartley Gaussian
  fields $h^\circ_x(\alpha)$ (`L1700–1707`).
- `discreteFourierMatrix`, `greenInvMatrix_spectral_decomp`, `spectralModeField`,
  `hamiltonian_hermitian_form`, `spectralModeField_star_eq_self`, `hamiltonian_eq_hermitian`,
  `hamiltonian_eq_two`, `hamiltonian_eq_hartley`: complex Fourier and general real Hartley
  Hamiltonian diagonalization (`\label{Hamiltonian:66a}`, `L1710–1713`).
- `precisionMatrix`, `precisionMatrix_isHermitian`, `precisionMatrix_posDef`,
  `det_precisionMatrix`, `hamiltonianReal`, `hamiltonianReal_scaledHartleyField`,
  `partitionFunction`, `jacobianFactor`, `norm_det_spectralTransform`,
  `integral_exp_neg_inner_posDef`, `partitionFunction_eq`, `partitionFunction_pos`: real precision
  matrix, Hartley Jacobian determinant $J$ (`L1719–1731`), and exact partition function $Z$ on
  $\mathbb{R}^{q^d}$ (`L1734–1736`).
- `choose_mul_multinomial_eq_multinomial_extendZero`, `neg_half_avg_log_eq_multinomial`,
  `two_div_q_pow_log_partitionFunction_eq_of_grouped`, `two_div_q_pow_log_partitionFunction_eq`:
  multinomial grouping of $\frac{2}{q^d} \log Z$ (`\label{kappa:00}`–`\label{mult:133}`,
  `L1740–1768`).
- `hamiltonian_hartley_witness`: unconditional non-vacuous witness on $q = 3, d = 1$.

## Source correspondence

- `GaussianCircle21SPARevision.tex` §4.6 (`\label{Hamiltonian:00}`, lines 1692–1768):
  - Scaled Hartley field $h^\circ_x(\alpha)$: lines 1700–1707.
  - `\label{Hamiltonian:66a}`: lines 1710–1713.
  - Hartley eigenvectors of $G$ and $G^{(-1)}$: lines 1698, 1715.
  - Jacobian $J$ via orthogonal Hartley transform: lines 1719–1731.
  - Partition function $Z$ on $\mathbb{R}^{q^d}$: lines 1734–1736.
  - `\label{kappa:00}`, `\label{kappa:01}`: lines 1740–1756.
  - `\label{mult:133}`: lines 1759–1768.
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators Matrix MatrixOrder ProbabilityTheory ENNReal RealInnerProductSpace
open MeasureTheory

public section

/-! ### 1. Inverse Killed Green Matrix and Quadratic Form Identity -/

/-- Inverse killed Green matrix $G^{(-1)}(\alpha) = I - \alpha P$
(`GaussianCircle21SPARevision.tex:1694, 1711`). -/
noncomputable def greenInvMatrix {ι : Type*} [DecidableEq ι]
    (P : Matrix ι ι ℝ) (α : ℝ) : Matrix ι ι ℝ :=
  1 - α • P

theorem greenInvMatrix_def {ι : Type*} [DecidableEq ι]
    (P : Matrix ι ι ℝ) (α : ℝ) :
    greenInvMatrix P α = 1 - α • P := (rfl)

@[simp]
theorem greenInvMatrix_apply {ι : Type*} [DecidableEq ι]
    (P : Matrix ι ι ℝ) (α : ℝ) (x y : ι) :
    greenInvMatrix P α x y = (if x = y then 1 else 0) - α * P x y := by
  simp [greenInvMatrix_def, Matrix.one_apply]

/-- Structural quadratic form identity for a symmetric stochastic transition matrix $P$ and
$\alpha \neq 0$, used to prove `precisionMatrix_posDef`:
$\frac{1}{4}\sum_{x,y} P_{xy}(g_x - g_y)^2 + \frac{1}{2}\frac{1-\alpha}{\alpha}\sum_x g_x^2
= \frac{1}{2\alpha}\sum_{x,y} G^{(-1)}(x, y; \alpha) g_x g_y$. -/
theorem quadraticForm_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP_symm : P.IsSymm)
    (hP_stoch : ProbabilityTheory.IsStochasticMatrix P)
    {α : ℝ} (hα : α ≠ 0) (g : ι → ℝ) :
    (1 / 4 : ℝ) * ∑ x : ι, ∑ y : ι, P x y * (g x - g y) ^ 2 +
        (1 / 2 : ℝ) * ((1 - α) / α) * ∑ x : ι, g x ^ 2 =
      (1 / (2 * α)) * ∑ x : ι, ∑ y : ι, greenInvMatrix P α x y * g x * g y := by
  have hrow : ∀ x : ι, ∑ y : ι, P x y = 1 := fun x ↦ hP_stoch.row_sum x
  have hcol : ∀ y : ι, ∑ x : ι, P x y = 1 := fun y ↦ by
    have hsy : ∀ x : ι, P x y = P y x := fun x ↦ (hP_symm.apply x y).symm
    simp_rw [hsy]
    exact hrow y
  have hsq : ∑ x : ι, ∑ y : ι, P x y * (g x - g y) ^ 2 =
      2 * ∑ x : ι, g x ^ 2 - 2 * ∑ x : ι, ∑ y : ι, P x y * g x * g y := by
    have hexp : ∀ x y : ι, P x y * (g x - g y) ^ 2 =
        g x ^ 2 * P x y + P x y * g y ^ 2 - 2 * (P x y * g x * g y) := fun x y ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hrow,
      mul_one]
    have hcol_sum : (∑ x : ι, ∑ y : ι, P x y * g y ^ 2) = ∑ x : ι, g x ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_mul, hcol y, one_mul]
    rw [hcol_sum]
    ring
  have hrhs : ∑ x : ι, ∑ y : ι, greenInvMatrix P α x y * g x * g y =
      ∑ x : ι, g x ^ 2 - α * ∑ x : ι, ∑ y : ι, P x y * g x * g y := by
    have hterm : ∀ x y : ι, greenInvMatrix P α x y * g x * g y =
        (if x = y then g x * g y else 0) - α * (P x y * g x * g y) := fun x y ↦ by
      rw [greenInvMatrix_apply]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, reduceIte,
      ← Finset.mul_sum, ← sq]
  rw [hsq, hrhs]
  field_simp [hα]
  ring

/-- Scale invariance of `quadraticForm_identity` under $g \mapsto c \cdot g$. -/
theorem quadraticForm_identity_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP_symm : P.IsSymm)
    (hP_stoch : ProbabilityTheory.IsStochasticMatrix P)
    {α : ℝ} (hα : α ≠ 0) (c : ℝ) (g : ι → ℝ) :
    (1 / 4 : ℝ) * ∑ x : ι, ∑ y : ι, P x y * ((c * g x) - (c * g y)) ^ 2 +
        (1 / 2 : ℝ) * ((1 - α) / α) * ∑ x : ι, (c * g x) ^ 2 =
      (1 / (2 * α)) * ∑ x : ι, ∑ y : ι, greenInvMatrix P α x y * (c * g x) * (c * g y) :=
  quadraticForm_identity hP_symm hP_stoch hα (fun x ↦ c * g x)

/-- Left inverse relation $(I - \alpha P) G_\alpha = I$ between `greenInvMatrix P α` and
`killedGreenMatrix P α` for any stochastic matrix $P$ and $0 \le \alpha < 1$. -/
theorem greenInvMatrix_mul_killedGreenMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    greenInvMatrix P α * Matrix.of (killedGreenMatrix P α) = 1 := by
  ext x y
  simp only [Matrix.mul_apply, greenInvMatrix_apply, Matrix.of_apply, Matrix.one_apply, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, ← Finset.mul_sum, mul_assoc]
  have hsum : ∀ z : ι, Summable fun t : ℕ ↦ α ^ t * (P ^ t) z y :=
    fun z ↦ summable_killedGreenMatrix_term hP hα0 hα1 z y
  have hsum_term : ∀ z : ι, Summable fun t : ℕ ↦ P x z * (α ^ t * (P ^ t) z y) :=
    fun z ↦ (hsum z).mul_left (P x z)
  have hcomm : ∑ z : ι, P x z * killedGreenMatrix P α z y =
      ∑' t : ℕ, α ^ t * (P ^ (t + 1)) x y := by
    simp_rw [killedGreenMatrix_def, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun z _ ↦ hsum_term z)]
    refine tsum_congr fun t ↦ ?_
    have hmul_pow : (P ^ (t + 1)) x y = ∑ z : ι, P x z * (P ^ t) z y := by
      rw [pow_succ', Matrix.mul_apply]
    rw [hmul_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ by ring
  rw [hcomm, ← tsum_mul_left, killedGreenMatrix_def,
    (summable_killedGreenMatrix_term hP hα0 hα1 x y).tsum_eq_zero_add]
  have hshift : (∑' t : ℕ, α * (α ^ t * (P ^ (t + 1)) x y)) =
      ∑' t : ℕ, α ^ (t + 1) * (P ^ (t + 1)) x y := by
    refine tsum_congr fun t ↦ by rw [← mul_assoc, ← pow_succ']
  rw [hshift, pow_zero, pow_zero, one_mul, Matrix.one_apply]
  ring

/-- Right inverse relation $G_\alpha (I - \alpha P) = I$. -/
theorem killedGreenMatrix_mul_greenInvMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Matrix.of (killedGreenMatrix P α) * greenInvMatrix P α = 1 :=
  mul_eq_one_comm.mp (greenInvMatrix_mul_killedGreenMatrix hP hα0 hα1)

/-- Complex character eigenvector identity for `greenInvMatrix` on a circulant transition
matrix (complex counterpart of `greenInvMatrix_hartley_eigenvector` at
`GaussianCircle21SPARevision.tex:1698, 1715`). -/
theorem greenInvMatrix_eigenvector {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℂ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP : ∀ x y, circulantKernel ρ x y = (P x y : ℂ)) (α : ℝ)
    (r x : Fin d → ZMod q) :
    ∑ y : Fin d → ZMod q, (greenInvMatrix P α x y : ℂ) * rootOfUnityPow q (innerZMod y r) =
      (1 - (α : ℂ) * ρ r) * rootOfUnityPow q (innerZMod x r) := by
  have hterm : ∀ y : Fin d → ZMod q,
      (greenInvMatrix P α x y : ℂ) * rootOfUnityPow q (innerZMod y r) =
        (if x = y then rootOfUnityPow q (innerZMod y r) else 0) -
          (α : ℂ) * (circulantKernel ρ x y * rootOfUnityPow q (innerZMod y r)) := by
    intro y
    rw [greenInvMatrix_apply, hP x y]
    split_ifs <;> simp <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, reduceIte,
    ← Finset.mul_sum, circulantKernel_eigenvector]
  ring

/-- Complex character eigenvector identity for `killedGreenMatrix` on a circulant stochastic
matrix (complex counterpart of `killedGreenMatrix_hartley_eigenvector` at
`GaussianCircle21SPARevision.tex:1698, 1715`). -/
theorem killedGreenMatrix_eigenvector {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℂ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_stoch : ProbabilityTheory.IsStochasticMatrix P)
    (hP : ∀ x y, circulantKernel ρ x y = (P x y : ℂ))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (r x : Fin d → ZMod q) :
    ∑ y : Fin d → ZMod q,
        (killedGreenMatrix P α x y : ℂ) * rootOfUnityPow q (innerZMod y r) =
      (1 - (α : ℂ) * ρ r)⁻¹ * rootOfUnityPow q (innerZMod x r) := by
  have h1α : (1 - (α : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hα1.ne'
  have hterm : ∀ y : Fin d → ZMod q,
      (killedGreenMatrix P α x y : ℂ) * rootOfUnityPow q (innerZMod y r) =
        (1 - (α : ℂ))⁻¹ * (killedGreenSpectral α ρ x y * rootOfUnityPow q (innerZMod y r)) := by
    intro y
    have hcirc := killedGreenMatrix_circulant ρ P hP_stoch hP hα0 hα1 x y
    rw [← hcirc]
    field_simp [h1α]
  have heig : ∑ y : Fin d → ZMod q,
      killedGreenSpectral α ρ x y * rootOfUnityPow q (innerZMod y r) =
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ r))⁻¹ * rootOfUnityPow q (innerZMod x r) := by
    simp_rw [killedGreenSpectral_def, ← circulantKernel_def]
    exact circulantKernel_eigenvector
      (fun s ↦ (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - ρ s))⁻¹) r x
  simp_rw [hterm, ← Finset.mul_sum, heig, ← mul_assoc]
  congr 1
  rw [← mul_inv, mul_comm (1 - (α : ℂ)) _]
  congr 1
  push_cast
  field_simp [h1α]
  ring

private lemma hartleyEntry_inner_mul {q d : ℕ} [NeZero q] (x y r : Fin d → ZMod q) :
    hartleyEntry q (innerZMod x r) * hartleyEntry q (innerZMod y r) =
      (rootOfUnityPow q (innerZMod (x - y) r)).re +
        (rootOfUnityPow q (innerZMod (x + y) r)).im := by
  have hre : (rootOfUnityPow q (innerZMod x r) * star (rootOfUnityPow q (innerZMod y r))).re =
      (rootOfUnityPow q (innerZMod (x - y) r)).re := by
    rw [← rootOfUnityPow_sub, innerZMod_sub_left]
  have him : (rootOfUnityPow q (innerZMod x r) * rootOfUnityPow q (innerZMod y r)).im =
      (rootOfUnityPow q (innerZMod (x + y) r)).im := by
    rw [← rootOfUnityPow_add, ← innerZMod_add_left]
  rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hre
  rw [Complex.mul_im] at him
  rw [hartleyEntry_eq_re_add_im, hartleyEntry_eq_re_add_im, ← hre, ← him]
  ring

/-- Real Hartley orthogonal factorization of `greenInvMatrix P α` for a symmetric circulant
transition matrix $P$ (`GaussianCircle21SPARevision.tex:1698, 1715`). -/
theorem greenInvMatrix_hartley_decomp {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℝ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_symm : P.IsSymm)
    (hP : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y = (P x y : ℂ)) (α : ℝ) :
    greenInvMatrix P α =
      hartleyTransformMatrix q d * Matrix.diagonal (fun r ↦ 1 - α * ρ r) *
        (hartleyTransformMatrix q d)ᵀ := by
  have hρ_even : ∀ r : Fin d → ZMod q, ρ (-r) = ρ r := by
    have hcirc_symm : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y =
        circulantKernel (fun r ↦ (ρ r : ℂ)) y x := fun x y ↦ by
      rw [hP x y, hP y x, hP_symm.apply x y]
    have hC := (circulantKernel_symm_iff (fun r ↦ (ρ r : ℂ))).mp hcirc_symm
    exact fun r ↦ Complex.ofReal_injective (hC r).symm
  have hq : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hsq : (Real.sqrt ((q : ℝ) ^ d))⁻¹ * (Real.sqrt ((q : ℝ) ^ d))⁻¹ = ((q : ℝ) ^ d)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (pow_nonneg (Nat.cast_nonneg q) d)]
  ext x y
  simp only [greenInvMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.transpose_apply, hartleyTransformMatrix_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsin_zero : ∑ r : Fin d → ZMod q,
      (1 - α * ρ r) * (rootOfUnityPow q (innerZMod (x + y) r)).im = 0 := by
    have hbij : ∑ r : Fin d → ZMod q,
        (1 - α * ρ (-r)) * (rootOfUnityPow q (innerZMod (x + y) (-r))).im =
        ∑ r : Fin d → ZMod q,
          (1 - α * ρ r) * (rootOfUnityPow q (innerZMod (x + y) r)).im :=
      Equiv.sum_comp (Equiv.neg (Fin d → ZMod q))
        (fun r ↦ (1 - α * ρ r) * (rootOfUnityPow q (innerZMod (x + y) r)).im)
    have hneg : ∑ r : Fin d → ZMod q,
        (1 - α * ρ (-r)) * (rootOfUnityPow q (innerZMod (x + y) (-r))).im =
        -∑ r : Fin d → ZMod q,
          (1 - α * ρ r) * (rootOfUnityPow q (innerZMod (x + y) r)).im := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hρ_even r, innerZMod_neg_right, rootOfUnityPow_neg, Complex.star_def,
        Complex.conj_im]
      ring
    linarith [hbij, hneg]
  have hcos_sum : ((q : ℝ) ^ d)⁻¹ * ∑ r : Fin d → ZMod q,
      (1 - α * ρ r) * (rootOfUnityPow q (innerZMod (x - y) r)).re =
      (if x = y then 1 else 0) - α * P x y := by
    have hc_eq : (1 / (q : ℂ) ^ d) * ∑ r : Fin d → ZMod q,
          ((1 - α * ρ r : ℝ) : ℂ) * rootOfUnityPow q (innerZMod (x - y) r) =
        (((if x = y then (1 : ℝ) else 0) - α * P x y : ℝ) : ℂ) := by
      have hsub : ∑ r : Fin d → ZMod q,
          ((1 - α * ρ r : ℝ) : ℂ) * rootOfUnityPow q (innerZMod (x - y) r) =
          ∑ r : Fin d → ZMod q, rootOfUnityPow q (innerZMod (x - y) r) -
            (α : ℂ) * ∑ r : Fin d → ZMod q,
              (ρ r : ℂ) * rootOfUnityPow q (innerZMod (x - y) r) := by
        simp_rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, sub_mul, one_mul,
          Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hsub, mul_sub, ← mul_assoc, mul_comm (1 / (q : ℂ) ^ d) (α : ℂ), mul_assoc,
        ← circulantKernel_def, hP x y, sum_rootOfUnity_inner_eq_ite]
      push_cast
      by_cases hxy : x = y
      · subst hxy; simp [hq]
      · simp [hxy, sub_ne_zero.mpr hxy]
    have hre := congrArg Complex.re hc_eq
    have hpre : (1 / (q : ℂ) ^ d) = ((((q : ℝ) ^ d)⁻¹ : ℝ) : ℂ) := by push_cast; rw [one_div]
    rw [hpre, Complex.re_ofReal_mul, Complex.re_sum] at hre
    simpa [Complex.re_ofReal_mul] using hre
  symm
  calc ∑ r : Fin d → ZMod q,
          (Real.sqrt ((q : ℝ) ^ d))⁻¹ * hartleyEntry q (innerZMod x r) * (1 - α * ρ r) *
            ((Real.sqrt ((q : ℝ) ^ d))⁻¹ * hartleyEntry q (innerZMod y r))
      = ∑ r : Fin d → ZMod q,
          (((q : ℝ) ^ d)⁻¹ * ((1 - α * ρ r) *
              (rootOfUnityPow q (innerZMod (x - y) r)).re) +
            ((q : ℝ) ^ d)⁻¹ * ((1 - α * ρ r) *
              (rootOfUnityPow q (innerZMod (x + y) r)).im)) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        trans ((Real.sqrt ((q : ℝ) ^ d))⁻¹ * (Real.sqrt ((q : ℝ) ^ d))⁻¹) * (1 - α * ρ r) *
            (hartleyEntry q (innerZMod x r) * hartleyEntry q (innerZMod y r))
        · ring
        · rw [hsq, hartleyEntry_inner_mul]; ring
    _ = ((q : ℝ) ^ d)⁻¹ * ∑ r : Fin d → ZMod q,
          (1 - α * ρ r) * (rootOfUnityPow q (innerZMod (x - y) r)).re +
        ((q : ℝ) ^ d)⁻¹ * ∑ r : Fin d → ZMod q,
          (1 - α * ρ r) * (rootOfUnityPow q (innerZMod (x + y) r)).im := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (if x = y then 1 else 0) - α * P x y := by rw [hsin_zero, mul_zero, add_zero, hcos_sum]

/-- Real Hartley eigenvector identity for `greenInvMatrix P α`
(`GaussianCircle21SPARevision.tex:1698, 1715`). -/
theorem greenInvMatrix_hartley_eigenvector {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℝ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_symm : P.IsSymm)
    (hP : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y = (P x y : ℂ))
    (α : ℝ) (r x : Fin d → ZMod q) :
    ∑ y : Fin d → ZMod q, greenInvMatrix P α x y * hartleyEntry q (innerZMod y r) =
      (1 - α * ρ r) * hartleyEntry q (innerZMod x r) := by
  have hmul : greenInvMatrix P α * hartleyTransformMatrix q d =
      hartleyTransformMatrix q d * Matrix.diagonal (fun s ↦ 1 - α * ρ s) := by
    rw [greenInvMatrix_hartley_decomp ρ P hP_symm hP α, Matrix.mul_assoc, Matrix.mul_assoc,
      hartleyTransformMatrix_transpose_mul_self, Matrix.mul_one]
  have hent := congrArg (fun M : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ ↦ M x r) hmul
  simp only [Matrix.mul_apply, hartleyTransformMatrix_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hent
  have hq_ne : (Real.sqrt ((q : ℝ) ^ d))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) d))
  have hL : (Real.sqrt ((q : ℝ) ^ d))⁻¹ * ∑ y : Fin d → ZMod q,
        greenInvMatrix P α x y * hartleyEntry q (innerZMod y r) =
      (Real.sqrt ((q : ℝ) ^ d))⁻¹ * ((1 - α * ρ r) * hartleyEntry q (innerZMod x r)) := by
    calc (Real.sqrt ((q : ℝ) ^ d))⁻¹ * ∑ y : Fin d → ZMod q,
          greenInvMatrix P α x y * hartleyEntry q (innerZMod y r)
        = ∑ y : Fin d → ZMod q, ((if x = y then 1 else 0) - α * P x y) *
            ((Real.sqrt ((q : ℝ) ^ d))⁻¹ * hartleyEntry q (innerZMod y r)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [greenInvMatrix_apply]; ring
      _ = (Real.sqrt ((q : ℝ) ^ d))⁻¹ * hartleyEntry q (innerZMod x r) * (1 - α * ρ r) := hent
      _ = _ := by ring
  exact mul_left_cancel₀ hq_ne hL

/-- Real Hartley eigenvector identity for `killedGreenMatrix P α`
(`GaussianCircle21SPARevision.tex:1698, 1715`). -/
theorem killedGreenMatrix_hartley_eigenvector {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℝ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_symm : P.IsSymm) (hP_stoch : ProbabilityTheory.IsStochasticMatrix P)
    (hP : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y = (P x y : ℂ))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (r x : Fin d → ZMod q) :
    ∑ y : Fin d → ZMod q, killedGreenMatrix P α x y * hartleyEntry q (innerZMod y r) =
      (1 - α * ρ r)⁻¹ * hartleyEntry q (innerZMod x r) := by
  have hρ_even : ∀ s : Fin d → ZMod q, ρ (-s) = ρ s := by
    have hcirc_symm : ∀ a b, circulantKernel (fun s ↦ (ρ s : ℂ)) a b =
        circulantKernel (fun s ↦ (ρ s : ℂ)) b a := fun a b ↦ by
      rw [hP a b, hP b a, hP_symm.apply a b]
    have hC := (circulantKernel_symm_iff (fun s ↦ (ρ s : ℂ))).mp hcirc_symm
    exact fun s ↦ Complex.ofReal_injective (hC s).symm
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
  have hre_circ : ∀ y : Fin d → ZMod q,
      (1 - α) * killedGreenMatrix P α x y =
        (killedGreenSpectral α (fun s ↦ (ρ s : ℂ)) x y).re := fun y ↦ by
    have h := congrArg Complex.re
      (killedGreenMatrix_circulant (fun s ↦ (ρ s : ℂ)) P hP_stoch hP hα0 hα1 x y)
    simpa using h
  have heig := killedGreenSpectral_re_hartley_eigenvector α hρ_even r x
  have hmul : (1 - α) *
        ∑ y : Fin d → ZMod q, killedGreenMatrix P α x y * hartleyEntry q (innerZMod y r) =
      (1 - α) * ((1 - α * ρ r)⁻¹ * hartleyEntry q (innerZMod x r)) := by
    calc (1 - α) * ∑ y, killedGreenMatrix P α x y * hartleyEntry q (innerZMod y r)
        = ∑ y, (killedGreenSpectral α (fun s ↦ (ρ s : ℂ)) x y).re *
            hartleyEntry q (innerZMod y r) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [← mul_assoc, hre_circ y]
      _ = (1 + (α / (1 - α)) * (1 - ρ r))⁻¹ * hartleyEntry q (innerZMod x r) := heig
      _ = ((1 - α) * (1 - α)⁻¹) *
            ((1 + (α / (1 - α)) * (1 - ρ r))⁻¹ * hartleyEntry q (innerZMod x r)) := by
          rw [mul_inv_cancel₀ h1α, one_mul]
      _ = (1 - α) * ((1 - α * ρ r)⁻¹ * hartleyEntry q (innerZMod x r)) := by
          have hfac : 1 - α * ρ r = (1 - α) * (1 + (α / (1 - α)) * (1 - ρ r)) := by
            field_simp [h1α]; ring
          rw [hfac, mul_inv]; ring
  exact mul_left_cancel₀ h1α hmul

/-! ### 2. Scaled Fields, Hartley & Fourier Matrices, and Hamiltonians (`Hamiltonian:66a`) -/

/-- Scaled complex Gaussian field $g_x(\alpha) = \sqrt{\frac{\alpha}{1 - \alpha}}\, g_x$,
the complex counterpart of `scaledHartleyField` (`GaussianCircle21SPARevision.tex:1700-1707`). -/
noncomputable def scaledSpectralField {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (x : Fin d → ZMod q) (ω : Ω) : ℂ :=
  (Real.sqrt (α / (1 - α)) : ℂ) * spectralGaussianField α ρ g x ω

theorem scaledSpectralField_def {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ) :
    scaledSpectralField α ρ g = fun x ω ↦
      (Real.sqrt (α / (1 - α)) : ℂ) * spectralGaussianField α ρ g x ω := (rfl)

@[simp]
theorem scaledSpectralField_apply {q d : ℕ} [NeZero q] {Ω : Type*}
    (α : ℝ) (ρ : (Fin d → ZMod q) → ℝ) (g : (Fin d → ZMod q) → Ω → ℝ)
    (x : Fin d → ZMod q) (ω : Ω) :
    scaledSpectralField α ρ g x ω =
      (Real.sqrt (α / (1 - α)) : ℂ) * spectralGaussianField α ρ g x ω := (rfl)

/-- Spectral expansion $g_x(\alpha) = q^{-d/2} \sum_{r \in \mathbb{Z}_q^d}
(\alpha^{-1} - \rho_r)^{-1/2} \theta_1^{x \cdot r} \mathfrak{g}_r$, complex counterpart of
`scaledHartleyField` (`GaussianCircle21SPARevision.tex:1700-1707`). -/
theorem scaledSpectralField_eq {q d : ℕ} [NeZero q] {Ω : Type*}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ρ : (Fin d → ZMod q) → ℝ)
    (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) :
    scaledSpectralField α ρ g x ω = (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ *
      ∑ r : Fin d → ZMod q, (Real.sqrt (α⁻¹ - ρ r) : ℂ)⁻¹ *
        rootOfUnityPow q (innerZMod x r) * (g r ω : ℂ) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hratio_pos : 0 < α / (1 - α) := div_pos hα0 h1α
  rw [scaledSpectralField_apply, spectralGaussianField_apply,
    mul_left_comm (Real.sqrt (α / (1 - α)) : ℂ) (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹,
    Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
  have hfac_eq : 1 + (α / (1 - α)) * (1 - ρ r) = (α / (1 - α)) * (α⁻¹ - ρ r) := by
    field_simp [hα0.ne', h1α.ne']
    ring
  have hsqrt_eq : Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) =
      Real.sqrt (α / (1 - α)) * Real.sqrt (α⁻¹ - ρ r) := by
    rw [hfac_eq, Real.sqrt_mul hratio_pos.le]
  have hsqrt_ne : (Real.sqrt (α / (1 - α)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hratio_pos)
  rw [hsqrt_eq, Complex.ofReal_mul, mul_inv]
  field_simp [hsqrt_ne]

/-- Covariance of `scaledSpectralField`. -/
theorem cov_scaledSpectralField {q d : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (x y : Fin d → ZMod q) :
    ∫ ω, scaledSpectralField α ρ g x ω * star (scaledSpectralField α ρ g y ω) ∂P =
      ((α / (1 - α) : ℝ) : ℂ) * killedGreenSpectral α (fun r ↦ (ρ r : ℂ)) x y := by
  have hstar_sqrt : star (Real.sqrt (α / (1 - α)) : ℂ) = (Real.sqrt (α / (1 - α)) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt (α / (1 - α)) : ℂ) * (Real.sqrt (α / (1 - α)) : ℂ) =
      ((α / (1 - α) : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (div_nonneg hα0 (sub_pos.mpr hα1).le)
  have hterm (ω : Ω) : scaledSpectralField α ρ g x ω * star (scaledSpectralField α ρ g y ω) =
      ((α / (1 - α) : ℝ) : ℂ) *
        (spectralGaussianField α ρ g x ω * star (spectralGaussianField α ρ g y ω)) := by
    rw [scaledSpectralField_apply, scaledSpectralField_apply, star_mul, hstar_sqrt]
    calc (Real.sqrt (α / (1 - α)) : ℂ) * spectralGaussianField α ρ g x ω *
          (star (spectralGaussianField α ρ g y ω) * (Real.sqrt (α / (1 - α)) : ℂ))
        = ((Real.sqrt (α / (1 - α)) : ℂ) * (Real.sqrt (α / (1 - α)) : ℂ)) *
            (spectralGaussianField α ρ g x ω * star (spectralGaussianField α ρ g y ω)) := by ring
      _ = ((α / (1 - α) : ℝ) : ℂ) *
            (spectralGaussianField α ρ g x ω * star (spectralGaussianField α ρ g y ω)) := by
          rw [hsq]
  simp_rw [hterm, integral_const_mul, cov_spectralGaussianField hg_ind hg_law hα0 hα1 hρ x y]

/-- Covariance of `scaledSpectralField` equals $\alpha G(x, y; \alpha)$. -/
theorem cov_scaledSpectralField_eq_mul_killedGreen {q d : ℕ} [NeZero q] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {g : (Fin d → ZMod q) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ r, ProbabilityTheory.HasLaw (g r) (ProbabilityTheory.gaussianReal 0 1) P)
    (Pmat : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_stoch : ProbabilityTheory.IsStochasticMatrix Pmat)
    (ρ : (Fin d → ZMod q) → ℝ)
    (hP_eq : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y = (Pmat x y : ℂ))
    (hρ : ∀ r, |ρ r| ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (x y : Fin d → ZMod q) :
    ∫ ω, scaledSpectralField α ρ g x ω * star (scaledSpectralField α ρ g y ω) ∂P =
      ((α * killedGreenMatrix Pmat α x y : ℝ) : ℂ) := by
  have h1α : (1 - (α : ℂ)) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hα1.ne'
  rw [cov_scaledSpectralField hg_ind hg_law hα0 hα1 hρ x y,
    ← killedGreenMatrix_circulant (fun r ↦ (ρ r : ℂ)) Pmat hP_stoch hP_eq hα0 hα1 x y]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
  field_simp [h1α]

/-- Real scaled Hartley field $h^\circ_x(\alpha) = q^{-d/2} \sum_{r \in \mathbb{Z}_q^d}
(\alpha^{-1} - \rho_r)^{-1/2} h^\circ_{x \cdot r} \mathfrak{g}_r$
(`GaussianCircle21SPARevision.tex:1700-1707`). -/
noncomputable def scaledHartleyField {q d : ℕ} [NeZero q] (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℝ) (gMode : (Fin d → ZMod q) → ℝ) (x : Fin d → ZMod q) : ℝ :=
  (Real.sqrt ((q : ℝ) ^ d))⁻¹ * ∑ r : Fin d → ZMod q,
    (Real.sqrt (α⁻¹ - ρ r))⁻¹ * hartleyEntry q (innerZMod x r) * gMode r

theorem scaledHartleyField_def {q d : ℕ} [NeZero q] (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℝ) (gMode : (Fin d → ZMod q) → ℝ) :
    scaledHartleyField α ρ gMode = fun x ↦ (Real.sqrt ((q : ℝ) ^ d))⁻¹ *
      ∑ r : Fin d → ZMod q, (Real.sqrt (α⁻¹ - ρ r))⁻¹ *
        hartleyEntry q (innerZMod x r) * gMode r := (rfl)

@[simp]
theorem scaledHartleyField_apply {q d : ℕ} [NeZero q] (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℝ) (gMode : (Fin d → ZMod q) → ℝ) (x : Fin d → ZMod q) :
    scaledHartleyField α ρ gMode x = (Real.sqrt ((q : ℝ) ^ d))⁻¹ *
      ∑ r : Fin d → ZMod q, (Real.sqrt (α⁻¹ - ρ r))⁻¹ *
        hartleyEntry q (innerZMod x r) * gMode r := (rfl)

/-- Rescaling `realHartleyGaussianField` by $\sqrt{\alpha / (1 - \alpha)}$ yields
`scaledHartleyField` (`GaussianCircle21SPARevision.tex:1700-1707`). -/
theorem mul_realHartleyGaussianField_eq_scaledHartleyField {q d : ℕ} [NeZero q] {Ω : Type*}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {ρ : (Fin d → ZMod q) → ℝ} (hρ : ∀ r, |ρ r| ≤ 1)
    (g : (Fin d → ZMod q) → Ω → ℝ) (x : Fin d → ZMod q) (ω : Ω) :
    Real.sqrt (α / (1 - α)) * realHartleyGaussianField α ρ g x ω =
      scaledHartleyField α ρ (fun r ↦ g r ω) x := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hratio_pos : 0 < α / (1 - α) := div_pos hα0 h1α
  rw [realHartleyGaussianField_apply, scaledHartleyField_apply,
    mul_left_comm (Real.sqrt (α / (1 - α))) (Real.sqrt ((q : ℝ) ^ d))⁻¹, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
  have hsub_pos : 0 < α⁻¹ - ρ r := by
    have : (1 : ℝ) < α⁻¹ := (one_lt_inv₀ hα0).mpr hα1
    linarith [(abs_le.mp (hρ r)).2]
  have hfac_eq : 1 + (α / (1 - α)) * (1 - ρ r) = (α⁻¹ - ρ r) * (α / (1 - α)) := by
    field_simp [hα0.ne', h1α.ne']
    ring
  have hsqrt_eq : Real.sqrt (1 + (α / (1 - α)) * (1 - ρ r)) =
      Real.sqrt (α⁻¹ - ρ r) * Real.sqrt (α / (1 - α)) := by
    rw [hfac_eq, Real.sqrt_mul hsub_pos.le]
  have hsqrt_ne : Real.sqrt (α / (1 - α)) ≠ 0 := Real.sqrt_ne_zero'.mpr hratio_pos
  rw [hsqrt_eq, mul_inv]
  field_simp [hsqrt_ne]

/-- Unitary discrete Fourier transform matrix $U_{xr} = q^{-d/2} \theta_1^{x \cdot r}$ on
$\mathbb{Z}_q^d$, the complex counterpart of `hartleyTransformMatrix`
(`GaussianCircle21SPARevision.tex:1719-1727`). -/
noncomputable def discreteFourierMatrix (q d : ℕ) :
    Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℂ :=
  Matrix.of fun x r ↦ (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * rootOfUnityPow q (innerZMod x r)

theorem discreteFourierMatrix_def (q d : ℕ) :
    discreteFourierMatrix q d = Matrix.of fun x r ↦
      (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * rootOfUnityPow q (innerZMod x r) := (rfl)

@[simp]
theorem discreteFourierMatrix_apply (q d : ℕ) (x r : Fin d → ZMod q) :
    discreteFourierMatrix q d x r =
      (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * rootOfUnityPow q (innerZMod x r) := (rfl)

theorem discreteFourierMatrix_conjTranspose_mul_self (q d : ℕ) [NeZero q] :
    (discreteFourierMatrix q d)ᴴ * discreteFourierMatrix q d = 1 := by
  have hsq : (Real.sqrt ((q : ℝ) ^ d) : ℂ) * (Real.sqrt ((q : ℝ) ^ d) : ℂ) = (q : ℂ) ^ d := by
    exact_mod_cast Real.mul_self_sqrt (pow_nonneg (Nat.cast_nonneg q) d)
  have hstar_q : star (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ = (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  ext r s
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, discreteFourierMatrix_apply,
    Matrix.one_apply]
  have hterm : ∀ x : Fin d → ZMod q,
      star ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * rootOfUnityPow q (innerZMod x r)) *
        ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * rootOfUnityPow q (innerZMod x s)) =
      ((q : ℂ) ^ d)⁻¹ * rootOfUnityPow q (innerZMod (s - r) x) := by
    intro x
    rw [star_mul, hstar_q, ← rootOfUnityPow_neg, ← innerZMod_neg_right, ← hsq, mul_inv]
    calc (rootOfUnityPow q (innerZMod x (-r)) * (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹) *
          ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * rootOfUnityPow q (innerZMod x s))
        = ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹) *
            (rootOfUnityPow q (innerZMod x s) * rootOfUnityPow q (innerZMod x (-r))) := by ring
      _ = ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹) *
            rootOfUnityPow q (innerZMod (s - r) x) := by
          rw [← rootOfUnityPow_add, ← innerZMod_add_right, ← sub_eq_add_neg,
            innerZMod_comm x (s - r)]
  simp_rw [hterm, ← Finset.mul_sum, sum_rootOfUnity_inner_eq_ite]
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs, sub_ne_zero.mpr (Ne.symm hrs)]

theorem discreteFourierMatrix_mul_conjTranspose (q d : ℕ) [NeZero q] :
    discreteFourierMatrix q d * (discreteFourierMatrix q d)ᴴ = 1 :=
  mul_eq_one_comm.mp (discreteFourierMatrix_conjTranspose_mul_self q d)

theorem discreteFourierMatrix_mem_unitaryGroup (q d : ℕ) [NeZero q] :
    discreteFourierMatrix q d ∈ Matrix.unitaryGroup (Fin d → ZMod q) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (discreteFourierMatrix_mul_conjTranspose q d)

theorem norm_det_discreteFourierMatrix (q d : ℕ) [NeZero q] :
    ‖(discreteFourierMatrix q d).det‖ = 1 := by
  have hmul : (discreteFourierMatrix q d).det * star ((discreteFourierMatrix q d).det) = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, discreteFourierMatrix_mul_conjTranspose,
      Matrix.det_one]
  have hnorm_sq : ‖(discreteFourierMatrix q d).det‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hmul
    rw [Complex.star_def, Complex.mul_conj'] at hre
    exact_mod_cast hre
  exact (sq_eq_one_iff.mp hnorm_sq).resolve_right
    (by linarith [norm_nonneg (discreteFourierMatrix q d).det])

/-- Spectral factorization of `(greenInvMatrix P α).map Complex.ofReal` via
`discreteFourierMatrix`. -/
theorem greenInvMatrix_spectral_decomp {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℂ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP : ∀ x y, circulantKernel ρ x y = (P x y : ℂ)) (α : ℝ) :
    (greenInvMatrix P α).map Complex.ofReal =
      discreteFourierMatrix q d * Matrix.diagonal (fun r ↦ 1 - (α : ℂ) * ρ r) *
        (discreteFourierMatrix q d)ᴴ := by
  have hsq : (Real.sqrt ((q : ℝ) ^ d) : ℂ) * (Real.sqrt ((q : ℝ) ^ d) : ℂ) = (q : ℂ) ^ d := by
    exact_mod_cast Real.mul_self_sqrt (pow_nonneg (Nat.cast_nonneg q) d)
  have hstar_q : star (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ = (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  ext x y
  simp only [Matrix.map_apply, greenInvMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, discreteFourierMatrix_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hrhs : ∑ r : Fin d → ZMod q,
      ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * rootOfUnityPow q (innerZMod x r)) *
        (1 - (α : ℂ) * ρ r) *
        star ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * rootOfUnityPow q (innerZMod y r)) =
      (1 / (q : ℂ) ^ d) * ∑ r : Fin d → ZMod q,
        (1 - (α : ℂ) * ρ r) * rootOfUnityPow q (innerZMod (x - y) r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [star_mul, hstar_q, ← rootOfUnityPow_neg, ← innerZMod_neg_left]
    calc ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * rootOfUnityPow q (innerZMod x r)) *
          (1 - (α : ℂ) * ρ r) *
          (rootOfUnityPow q (innerZMod (-y) r) * (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹)
        = ((Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹) *
            (1 - (α : ℂ) * ρ r) *
            (rootOfUnityPow q (innerZMod x r) * rootOfUnityPow q (innerZMod (-y) r)) := by ring
      _ = (1 / (q : ℂ) ^ d) * ((1 - (α : ℂ) * ρ r) *
            rootOfUnityPow q (innerZMod (x - y) r)) := by
          rw [← mul_inv, hsq, ← one_div, ← rootOfUnityPow_add, ← innerZMod_add_left,
            ← sub_eq_add_neg, mul_assoc]
  rw [hrhs]
  simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, mul_sub]
  have h1 : (1 / (q : ℂ) ^ d) * ∑ r : Fin d → ZMod q, rootOfUnityPow q (innerZMod (x - y) r) =
      if x = y then 1 else 0 := by
    rw [sum_rootOfUnity_inner_eq_ite]
    have hq : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
    by_cases hxy : x = y
    · subst hxy; simp [hq]
    · simp [hxy, sub_ne_zero.mpr hxy]
  have h2 : (1 / (q : ℂ) ^ d) *
      ∑ r : Fin d → ZMod q, (α : ℂ) * ρ r * rootOfUnityPow q (innerZMod (x - y) r) =
      (α : ℂ) * (P x y : ℂ) := by
    rw [← hP x y, circulantKernel_def]
    simp_rw [mul_assoc (α : ℂ), ← Finset.mul_sum]
    ring
  rw [h1, h2]
  push_cast
  split_ifs <;> simp

/-- Deterministic complex mode transform $g_x(\alpha) = q^{-d/2} \sum_r
(\alpha^{-1} - \rho_r)^{-1/2} \theta_1^{x \cdot r} \mathfrak{g}_r$, the complex counterpart
of `scaledHartleyField` (`GaussianCircle21SPARevision.tex:1703-1707`). -/
noncomputable def spectralModeField {q d : ℕ} [NeZero q] (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℝ) (gMode : (Fin d → ZMod q) → ℂ) (x : Fin d → ZMod q) : ℂ :=
  (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ * ∑ r : Fin d → ZMod q,
    (Real.sqrt (α⁻¹ - ρ r) : ℂ)⁻¹ * rootOfUnityPow q (innerZMod x r) * gMode r

theorem spectralModeField_def {q d : ℕ} [NeZero q] (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℝ) (gMode : (Fin d → ZMod q) → ℂ) :
    spectralModeField α ρ gMode = fun x ↦ (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ *
      ∑ r : Fin d → ZMod q, (Real.sqrt (α⁻¹ - ρ r) : ℂ)⁻¹ *
        rootOfUnityPow q (innerZMod x r) * gMode r := (rfl)

@[simp]
theorem spectralModeField_apply {q d : ℕ} [NeZero q] (α : ℝ)
    (ρ : (Fin d → ZMod q) → ℝ) (gMode : (Fin d → ZMod q) → ℂ) (x : Fin d → ZMod q) :
    spectralModeField α ρ gMode x = (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ *
      ∑ r : Fin d → ZMod q, (Real.sqrt (α⁻¹ - ρ r) : ℂ)⁻¹ *
        rootOfUnityPow q (innerZMod x r) * gMode r := (rfl)

/-- Hermitian quadratic form identity for `spectralModeField` for arbitrary complex modes
`gMode`: $\frac{1}{2\alpha} \sum_{x,y} G^{(-1)}(x, y; \alpha) \overline{g_x(\alpha)}
g_y(\alpha) = \frac{1}{2} \sum_r \|\mathfrak{g}_r\|^2$. -/
theorem hamiltonian_hermitian_form {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℝ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y = (P x y : ℂ))
    (hρ : ∀ r, |ρ r| ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (gMode : (Fin d → ZMod q) → ℂ) :
    (1 / (2 * (α : ℂ))) * ∑ x : Fin d → ZMod q, ∑ y : Fin d → ZMod q,
        (greenInvMatrix P α x y : ℂ) *
          star (spectralModeField α ρ gMode x) * spectralModeField α ρ gMode y =
      (1 / 2 : ℂ) * ∑ r : Fin d → ZMod q, ((‖gMode r‖ ^ 2 : ℝ) : ℂ) := by
  let U := discreteFourierMatrix q d
  let w : (Fin d → ZMod q) → ℂ := fun r ↦ (Real.sqrt (α⁻¹ - ρ r) : ℂ)⁻¹ * gMode r
  let v : (Fin d → ZMod q) → ℂ := U *ᵥ w
  have hv_eq : ∀ x : Fin d → ZMod q, spectralModeField α ρ gMode x = v x := fun x ↦ by
    simp only [spectralModeField_apply, v, Matrix.mulVec, dotProduct, U,
      discreteFourierMatrix_apply, w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hmat : ∑ x : Fin d → ZMod q, ∑ y : Fin d → ZMod q,
      (greenInvMatrix P α x y : ℂ) * star (v x) * v y =
      star v ⬝ᵥ (((greenInvMatrix P α).map Complex.ofReal) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hdecomp : ((greenInvMatrix P α).map Complex.ofReal) *ᵥ v =
      U *ᵥ (Matrix.diagonal (fun r ↦ 1 - (α : ℂ) * (ρ r : ℂ)) *ᵥ w) := by
    rw [greenInvMatrix_spectral_decomp (fun r ↦ (ρ r : ℂ)) P hP α, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc (U * _), Matrix.mul_assoc U,
      discreteFourierMatrix_conjTranspose_mul_self, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hstar_v : star v = star w ᵥ* Uᴴ := by
    ext x
    simp [v, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
      mul_comm]
  have hform : star v ⬝ᵥ (((greenInvMatrix P α).map Complex.ofReal) *ᵥ v) =
      ∑ r : Fin d → ZMod q, (1 - (α : ℂ) * (ρ r : ℂ)) * (star (w r) * w r) := by
    rw [hdecomp, hstar_v, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      discreteFourierMatrix_conjTranspose_mul_self, Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hterm : ∀ r : Fin d → ZMod q,
      (1 - (α : ℂ) * (ρ r : ℂ)) * (star (w r) * w r) =
        (α : ℂ) * ((‖gMode r‖ ^ 2 : ℝ) : ℂ) := by
    intro r
    have hsub_pos : 0 < α⁻¹ - ρ r := by
      have : (1 : ℝ) < α⁻¹ := (one_lt_inv₀ hα0).mpr hα1
      linarith [(abs_le.mp (hρ r)).2]
    have hsub_ne : ((α : ℂ)⁻¹ - (ρ r : ℂ)) ≠ 0 := by exact_mod_cast hsub_pos.ne'
    have hsq : (Real.sqrt (α⁻¹ - ρ r) : ℂ) * (Real.sqrt (α⁻¹ - ρ r) : ℂ) =
        ((α⁻¹ - ρ r : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hsub_pos.le
    have hnorm : star (gMode r) * gMode r = ((‖gMode r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']
      push_cast; rfl
    have hfac : 1 - (α : ℂ) * (ρ r : ℂ) = (α : ℂ) * ((α⁻¹ - ρ r : ℝ) : ℂ) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hα0.ne']
    have hsqrt_star : star (Real.sqrt (α⁻¹ - ρ r) : ℂ) = (Real.sqrt (α⁻¹ - ρ r) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hw_sq : star (w r) * w r = (((α⁻¹ - ρ r : ℝ) : ℂ))⁻¹ * ((‖gMode r‖ ^ 2 : ℝ) : ℂ) := by
      rw [show w r = (Real.sqrt (α⁻¹ - ρ r) : ℂ)⁻¹ * gMode r from rfl,
        star_mul, star_inv₀, hsqrt_star]
      calc (star (gMode r) * (Real.sqrt (α⁻¹ - ρ r) : ℂ)⁻¹) *
            ((Real.sqrt (α⁻¹ - ρ r) : ℂ)⁻¹ * gMode r)
          = ((Real.sqrt (α⁻¹ - ρ r) : ℂ) * (Real.sqrt (α⁻¹ - ρ r) : ℂ))⁻¹ *
              (star (gMode r) * gMode r) := by rw [mul_inv]; ring
        _ = (((α⁻¹ - ρ r : ℝ) : ℂ))⁻¹ * ((‖gMode r‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, hnorm]
    rw [hw_sq, hfac, mul_assoc, ← mul_assoc ((α⁻¹ - ρ r : ℝ) : ℂ),
      mul_inv_cancel₀ (by push_cast; exact hsub_ne), one_mul]
  simp_rw [hv_eq]
  rw [hmat, hform]
  simp_rw [hterm, ← Finset.mul_sum]
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  field_simp [hαC]

/-- Conjugating `spectralModeField α ρ gMode x` leaves it invariant (hence real-valued) when
$\rho_{-r} = \rho_r$ and $\mathfrak{g}_{-r} = \overline{\mathfrak{g}_r}$. -/
theorem spectralModeField_star_eq_self {q d : ℕ} [NeZero q] (α : ℝ)
    {ρ : (Fin d → ZMod q) → ℝ} (hρ_even : ∀ r, ρ (-r) = ρ r)
    {gMode : (Fin d → ZMod q) → ℂ} (hg_herm : ∀ r, gMode (-r) = star (gMode r))
    (x : Fin d → ZMod q) :
    star (spectralModeField α ρ gMode x) = spectralModeField α ρ gMode x := by
  have hstar_q : star (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ = (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hstar_r : ∀ r : Fin d → ZMod q,
      star (Real.sqrt (α⁻¹ - ρ r) : ℂ)⁻¹ = (Real.sqrt (α⁻¹ - ρ r) : ℂ)⁻¹ := fun r ↦ by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [spectralModeField_apply, star_mul, hstar_q, mul_comm, star_sum]
  congr 1
  refine (Equiv.sum_comp (Equiv.neg (Fin d → ZMod q)) _).symm.trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Equiv.neg_apply]
  rw [star_mul, star_mul, hstar_r, ← rootOfUnityPow_neg, ← innerZMod_neg_right, neg_neg,
    hρ_even r, hg_herm r, star_star]
  ring

/-- Complex Hermitian counterpart of `hamiltonian_eq_hartley` (`gMode (-r) = star (gMode r)`):
$\frac{1}{2\alpha}\sum_{x,y} G^{(-1)}(x,y;\alpha) g_x(\alpha) g_y(\alpha)
= \frac{1}{2} \sum_r \|\mathfrak{g}_r\|^2$ (`GaussianCircle21SPARevision.tex:1710-1713`). -/
theorem hamiltonian_eq_hermitian {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℝ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_symm : P.IsSymm)
    (hP : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y = (P x y : ℂ))
    (hρ : ∀ r, |ρ r| ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {gMode : (Fin d → ZMod q) → ℂ} (hg_herm : ∀ r, gMode (-r) = star (gMode r)) :
    (1 / (2 * (α : ℂ))) * ∑ x : Fin d → ZMod q, ∑ y : Fin d → ZMod q,
        (greenInvMatrix P α x y : ℂ) *
          spectralModeField α ρ gMode x * spectralModeField α ρ gMode y =
      (1 / 2 : ℂ) * ∑ r : Fin d → ZMod q, ((‖gMode r‖ ^ 2 : ℝ) : ℂ) := by
  have hρ_even : ∀ r : Fin d → ZMod q, ρ (-r) = ρ r := by
    have hcirc_symm : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y =
        circulantKernel (fun r ↦ (ρ r : ℂ)) y x := fun x y ↦ by
      rw [hP x y, hP y x, hP_symm.apply x y]
    have hC := (circulantKernel_symm_iff (fun r ↦ (ρ r : ℂ))).mp hcirc_symm
    exact fun r ↦ Complex.ofReal_injective (hC r).symm
  have hstar : ∀ x, spectralModeField α ρ gMode x = star (spectralModeField α ρ gMode x) :=
    fun x ↦ (spectralModeField_star_eq_self α hρ_even hg_herm x).symm
  calc (1 / (2 * (α : ℂ))) * ∑ x : Fin d → ZMod q, ∑ y : Fin d → ZMod q,
        (greenInvMatrix P α x y : ℂ) *
          spectralModeField α ρ gMode x * spectralModeField α ρ gMode y
      = (1 / (2 * (α : ℂ))) * ∑ x : Fin d → ZMod q, ∑ y : Fin d → ZMod q,
          (greenInvMatrix P α x y : ℂ) *
            star (spectralModeField α ρ gMode x) * spectralModeField α ρ gMode y := by
        congr 1; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        conv_lhs => rw [hstar x]
    _ = (1 / 2 : ℂ) * ∑ r : Fin d → ZMod q, ((‖gMode r‖ ^ 2 : ℝ) : ℂ) :=
        hamiltonian_hermitian_form ρ P hP hρ hα0 hα1 gMode

/-- Complex spectral-mode Hamiltonian identity for $q = 2$ and real $\mathfrak{g}_r$:
$\frac{1}{2\alpha}\sum_{x,y} G^{(-1)}(x,y;\alpha) g_x(\alpha) g_y(\alpha)
= \frac{1}{2} \sum_r \mathfrak{g}_r^2$ (`GaussianCircle21SPARevision.tex:1710-1713`). -/
theorem hamiltonian_eq_two {d : ℕ}
    (ρ : (Fin d → ZMod 2) → ℝ) (P : Matrix (Fin d → ZMod 2) (Fin d → ZMod 2) ℝ)
    (hP_symm : P.IsSymm)
    (hP : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y = (P x y : ℂ))
    (hρ : ∀ r, |ρ r| ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (gMode : (Fin d → ZMod 2) → ℝ) :
    (1 / (2 * (α : ℂ))) * ∑ x : Fin d → ZMod 2, ∑ y : Fin d → ZMod 2,
        (greenInvMatrix P α x y : ℂ) *
          spectralModeField α ρ (fun r ↦ (gMode r : ℂ)) x *
            spectralModeField α ρ (fun r ↦ (gMode r : ℂ)) y =
      (1 / 2 : ℂ) * ∑ r : Fin d → ZMod 2, (gMode r : ℂ) ^ 2 := by
  have hneg2 : ∀ a : ZMod 2, -a = a := by decide
  have hneg : ∀ r : Fin d → ZMod 2, -r = r := fun r ↦ funext fun i ↦ hneg2 (r i)
  have hg_herm : ∀ r : Fin d → ZMod 2, (gMode (-r) : ℂ) = star (gMode r : ℂ) := fun r ↦ by
    rw [hneg r, Complex.star_def, Complex.conj_ofReal]
  rw [hamiltonian_eq_hermitian ρ P hP_symm hP hρ hα0 hα1 hg_herm]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]

/-- **Equation `Hamiltonian:66a` (`GaussianCircle21SPARevision.tex:1710-1713`)**: for all
$q \ge 1$ and symmetric circulant transition matrix $P$ with real eigenvalues $(\rho_r)$,
$\frac{1}{2\alpha} \sum_{x,y} G^{(-1)}(x,y;\alpha) h^\circ_x(\alpha) h^\circ_y(\alpha)
= \frac{1}{2} \sum_r \mathfrak{g}_r^2$. -/
theorem hamiltonian_eq_hartley {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℝ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_symm : P.IsSymm)
    (hP : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y = (P x y : ℂ))
    (hρ : ∀ r, |ρ r| ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (gMode : (Fin d → ZMod q) → ℝ) :
    (1 / (2 * α)) * ∑ x : Fin d → ZMod q, ∑ y : Fin d → ZMod q,
        greenInvMatrix P α x y * scaledHartleyField α ρ gMode x *
          scaledHartleyField α ρ gMode y =
      (1 / 2 : ℝ) * ∑ r : Fin d → ZMod q, gMode r ^ 2 := by
  let H := hartleyTransformMatrix q d
  let w : (Fin d → ZMod q) → ℝ := fun r ↦ (Real.sqrt (α⁻¹ - ρ r))⁻¹ * gMode r
  let v : (Fin d → ZMod q) → ℝ := H *ᵥ w
  have hv_eq : ∀ x : Fin d → ZMod q, scaledHartleyField α ρ gMode x = v x := fun x ↦ by
    simp only [scaledHartleyField_apply, v, Matrix.mulVec, dotProduct, H,
      hartleyTransformMatrix_apply, w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hmat : ∑ x : Fin d → ZMod q, ∑ y : Fin d → ZMod q,
      greenInvMatrix P α x y * v x * v y = v ⬝ᵥ (greenInvMatrix P α *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hdecomp : greenInvMatrix P α *ᵥ v =
      H *ᵥ (Matrix.diagonal (fun r ↦ 1 - α * ρ r) *ᵥ w) := by
    rw [greenInvMatrix_hartley_decomp ρ P hP_symm hP α, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc (H * _), Matrix.mul_assoc H,
      hartleyTransformMatrix_transpose_mul_self, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hform : v ⬝ᵥ (greenInvMatrix P α *ᵥ v) =
      ∑ r : Fin d → ZMod q, (1 - α * ρ r) * (w r * w r) := by
    rw [hdecomp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, hartleyTransformMatrix_transpose_mul_self, Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hterm : ∀ r : Fin d → ZMod q, (1 - α * ρ r) * (w r * w r) = α * gMode r ^ 2 := by
    intro r
    have hsub_pos : 0 < α⁻¹ - ρ r := by
      have : (1 : ℝ) < α⁻¹ := (one_lt_inv₀ hα0).mpr hα1
      linarith [(abs_le.mp (hρ r)).2]
    have hsq : Real.sqrt (α⁻¹ - ρ r) * Real.sqrt (α⁻¹ - ρ r) = α⁻¹ - ρ r :=
      Real.mul_self_sqrt hsub_pos.le
    have hfac : 1 - α * ρ r = α * (α⁻¹ - ρ r) := by
      field_simp [hα0.ne']
    have hw_sq : w r * w r = (α⁻¹ - ρ r)⁻¹ * gMode r ^ 2 := by
      dsimp only [w]
      calc ((Real.sqrt (α⁻¹ - ρ r))⁻¹ * gMode r) * ((Real.sqrt (α⁻¹ - ρ r))⁻¹ * gMode r)
          = (Real.sqrt (α⁻¹ - ρ r) * Real.sqrt (α⁻¹ - ρ r))⁻¹ * gMode r ^ 2 := by
            rw [mul_inv]; ring
        _ = (α⁻¹ - ρ r)⁻¹ * gMode r ^ 2 := by rw [hsq]
    rw [hw_sq, hfac, mul_assoc, ← mul_assoc (α⁻¹ - ρ r), mul_inv_cancel₀ hsub_pos.ne', one_mul]
  simp_rw [hv_eq]
  rw [hmat, hform]
  simp_rw [hterm, ← Finset.mul_sum]
  field_simp [hα0.ne']

/-! ### 3. Precision Matrix, Jacobian `J`, and Partition Function `Z` -/

/-- Real precision matrix $\alpha^{-1} G^{(-1)}(\alpha) = \alpha^{-1} I - P$ on a finite index
type `ι` (`GaussianCircle21SPARevision.tex:1711`). -/
noncomputable def precisionMatrix {ι : Type*} [DecidableEq ι]
    (P : Matrix ι ι ℝ) (α : ℝ) : Matrix ι ι ℝ :=
  α⁻¹ • greenInvMatrix P α

theorem precisionMatrix_def {ι : Type*} [DecidableEq ι]
    (P : Matrix ι ι ℝ) (α : ℝ) :
    precisionMatrix P α = α⁻¹ • greenInvMatrix P α := (rfl)

@[simp]
theorem precisionMatrix_apply {ι : Type*} [DecidableEq ι]
    (P : Matrix ι ι ℝ) (α : ℝ) (x y : ι) :
    precisionMatrix P α x y = α⁻¹ * ((if x = y then 1 else 0) - α * P x y) := by
  simp [precisionMatrix_def]

theorem precisionMatrix_isHermitian {ι : Type*} [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP_symm : P.IsSymm) (α : ℝ) :
    (precisionMatrix P α).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, precisionMatrix_def,
    greenInvMatrix_def, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_smul, hP_symm.eq]

/-- Positive definiteness of `precisionMatrix P α` for any symmetric stochastic matrix $P$ and
$0 < \alpha < 1$, proved via `quadraticForm_identity`. -/
theorem precisionMatrix_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP_symm : P.IsSymm)
    (hP_stoch : ProbabilityTheory.IsStochasticMatrix P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (precisionMatrix P α).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨precisionMatrix_isHermitian hP_symm α, fun g hg ↦ ?_⟩
  have hdot_raw : star g ⬝ᵥ ((precisionMatrix P α) *ᵥ g) =
      α⁻¹ * ∑ x : ι, ∑ y : ι, greenInvMatrix P α x y * g x * g y := by
    simp only [dotProduct, star_trivial, Matrix.mulVec, precisionMatrix_def,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hdot : star g ⬝ᵥ ((precisionMatrix P α) *ᵥ g) =
      2 * ((1 / (2 * α)) * ∑ x : ι, ∑ y : ι, greenInvMatrix P α x y * g x * g y) := by
    rw [hdot_raw]
    field_simp [hα0.ne']
  rw [hdot, ← quadraticForm_identity hP_symm hP_stoch hα0.ne' g]
  have h1 : 0 ≤ (1 / 4 : ℝ) * ∑ x : ι, ∑ y : ι, P x y * (g x - g y) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hP_stoch.nonneg x y) (sq_nonneg _))
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hg
  have hg_sq : 0 < ∑ x : ι, g x ^ 2 :=
    lt_of_lt_of_le (sq_pos_iff.mpr hx₀)
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg (g x)) (Finset.mem_univ x₀))
  have h2 : 0 < (1 / 2 : ℝ) * ((1 - α) / α) * ∑ x : ι, g x ^ 2 :=
    mul_pos (mul_pos (by positivity) (div_pos (sub_pos.mpr hα1) hα0)) hg_sq
  nlinarith

/-- Determinant of `precisionMatrix P α` for a real circulant matrix:
$\det(\alpha^{-1} G^{(-1)}(\alpha)) = \prod_{r \in \mathbb{Z}_q^d} (\alpha^{-1} - \rho_r)$. -/
theorem det_precisionMatrix {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℝ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y = (P x y : ℂ))
    {α : ℝ} (hα : α ≠ 0) :
    (precisionMatrix P α).det = ∏ r : Fin d → ZMod q, (α⁻¹ - ρ r) := by
  apply Complex.ofReal_injective
  have hdet_map : ((precisionMatrix P α).det : ℂ) =
      ((precisionMatrix P α).map Complex.ofReal).det :=
    RingHom.map_det Complex.ofRealHom (precisionMatrix P α)
  have hmap : (precisionMatrix P α).map Complex.ofReal =
      discreteFourierMatrix q d * Matrix.diagonal (fun r ↦ (α : ℂ)⁻¹ - (ρ r : ℂ)) *
        (discreteFourierMatrix q d)ᴴ := by
    have hsmul : (precisionMatrix P α).map Complex.ofReal =
        (α : ℂ)⁻¹ • (greenInvMatrix P α).map Complex.ofReal := by
      ext x y; simp [precisionMatrix_def]
    rw [hsmul, greenInvMatrix_spectral_decomp (fun r ↦ (ρ r : ℂ)) P hP α,
      ← Matrix.smul_mul, ← Matrix.mul_smul (discreteFourierMatrix q d)]
    congr 2
    ext r s
    have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hrs
    · field_simp [hαC]
    · simp
  rw [hdet_map, hmap, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    discreteFourierMatrix_mul_conjTranspose, Matrix.det_one, one_mul, Matrix.det_diagonal]
  simp [Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_inv]

/-- Real Hamiltonian $\mathcal{H}(g) = \frac{1}{2}\langle g, (\alpha^{-1} G^{(-1)}(\alpha)) g
\rangle$ on `EuclideanSpace ℝ ι` (`GaussianCircle21SPARevision.tex:1710-1713, 1734`). -/
noncomputable def hamiltonianReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * ⟪g, (precisionMatrix P α).toEuclideanLin g⟫

theorem hamiltonianReal_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (α : ℝ) :
    hamiltonianReal P α = fun g ↦ (1 / 2 : ℝ) * ⟪g, (precisionMatrix P α).toEuclideanLin g⟫ :=
  (rfl)

@[simp]
theorem hamiltonianReal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (α : ℝ) (g : EuclideanSpace ℝ ι) :
    hamiltonianReal P α g = (1 / 2 : ℝ) * ⟪g, (precisionMatrix P α).toEuclideanLin g⟫ := (rfl)

/-- `hamiltonianReal` evaluated on `scaledHartleyField` equals
$\frac{1}{2} \sum_r \mathfrak{g}_r^2$ (`\label{Hamiltonian:66a}`,
`GaussianCircle21SPARevision.tex:1710-1713`). -/
theorem hamiltonianReal_scaledHartleyField {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℝ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_symm : P.IsSymm)
    (hP : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y = (P x y : ℂ))
    (hρ : ∀ r, |ρ r| ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (gMode : (Fin d → ZMod q) → ℝ) :
    hamiltonianReal P α
        ((WithLp.equiv 2 ((Fin d → ZMod q) → ℝ)).symm (scaledHartleyField α ρ gMode)) =
      (1 / 2 : ℝ) * ∑ r : Fin d → ZMod q, gMode r ^ 2 := by
  rw [hamiltonianReal_apply, EuclideanSpace.inner_eq_star_dotProduct]
  change (1 / 2 : ℝ) * (((Matrix.toLpLin 2 2 (precisionMatrix P α))
    ((WithLp.equiv 2 ((Fin d → ZMod q) → ℝ)).symm (scaledHartleyField α ρ gMode))).ofLp ⬝ᵥ
    star (scaledHartleyField α ρ gMode)) = _
  rw [Matrix.toLpLin_apply]
  change (1 / 2 : ℝ) * ((precisionMatrix P α *ᵥ scaledHartleyField α ρ gMode) ⬝ᵥ
    star (scaledHartleyField α ρ gMode)) = _
  have hdot : (precisionMatrix P α *ᵥ scaledHartleyField α ρ gMode) ⬝ᵥ
      star (scaledHartleyField α ρ gMode) =
      α⁻¹ * ∑ x : Fin d → ZMod q, ∑ y : Fin d → ZMod q,
        greenInvMatrix P α x y * scaledHartleyField α ρ gMode x *
          scaledHartleyField α ρ gMode y := by
    simp only [dotProduct, star_trivial, Matrix.mulVec, precisionMatrix_def,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hdot, ← mul_assoc, show (1 / 2 : ℝ) * α⁻¹ = 1 / (2 * α) by ring]
  exact hamiltonian_eq_hartley ρ P hP_symm hP hρ hα0 hα1 gMode

/-- Partition function $Z = \int_{\mathbb{R}^{\iota}} e^{-\beta \mathcal{H}(g)}\,dg$
(`GaussianCircle21SPARevision.tex:1734-1736`). -/
noncomputable def partitionFunction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (α β : ℝ) : ℝ :=
  ∫ g : EuclideanSpace ℝ ι, Real.exp (-β * hamiltonianReal P α g)

theorem partitionFunction_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (α β : ℝ) :
    partitionFunction P α β =
      ∫ g : EuclideanSpace ℝ ι, Real.exp (-β * hamiltonianReal P α g) := (rfl)

/-- Spectral Jacobian factor $J = \alpha^{q^d/2} \prod_{r \in \mathbb{Z}_q^d}
(1 - \alpha \rho_r)^{-1/2}$ (`GaussianCircle21SPARevision.tex:1719-1731`). -/
noncomputable def jacobianFactor {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℝ) (α : ℝ) : ℝ :=
  α ^ ((q : ℝ) ^ d / 2) * ∏ r : Fin d → ZMod q, (Real.sqrt (1 - α * ρ r))⁻¹

theorem jacobianFactor_def {q d : ℕ} [NeZero q] (ρ : (Fin d → ZMod q) → ℝ) (α : ℝ) :
    jacobianFactor ρ α =
      α ^ ((q : ℝ) ^ d / 2) * ∏ r : Fin d → ZMod q, (Real.sqrt (1 - α * ρ r))⁻¹ := (rfl)

/-- **Jacobian Determinant (`GaussianCircle21SPARevision.tex:1719-1731`)**: absolute determinant
of the real Hartley change-of-variables matrix equals `jacobianFactor ρ α`. -/
theorem norm_det_spectralTransform {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℝ) (hρ : ∀ r, |ρ r| ≤ 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    |(hartleyTransformMatrix q d *
        Matrix.diagonal (fun r ↦ (Real.sqrt (α⁻¹ - ρ r))⁻¹)).det| =
      jacobianFactor ρ α := by
  rw [Matrix.det_mul, Matrix.det_diagonal, abs_mul, abs_det_hartleyTransformMatrix, one_mul,
    Finset.abs_prod, jacobianFactor_def]
  have hterm : ∀ r : Fin d → ZMod q,
      |(Real.sqrt (α⁻¹ - ρ r))⁻¹| = Real.sqrt α * (Real.sqrt (1 - α * ρ r))⁻¹ := by
    intro r
    have hsub_pos : 0 < α⁻¹ - ρ r := by
      have : (1 : ℝ) < α⁻¹ := (one_lt_inv₀ hα0).mpr hα1
      linarith [(abs_le.mp (hρ r)).2]
    have hfac : α⁻¹ - ρ r = α⁻¹ * (1 - α * ρ r) := by
      field_simp [hα0.ne']
    rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hsub_pos)), hfac,
      Real.sqrt_mul (inv_nonneg.mpr hα0.le), Real.sqrt_inv, mul_inv, inv_inv]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hα0.le]
  push_cast
  ring_nf

private lemma integral_exp_neg_norm_sq_half (ι : Type*) [Fintype ι] :
    ∫ u : EuclideanSpace ℝ ι, Real.exp (-‖u‖ ^ 2 / 2) =
      (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) := by
  let f : EuclideanSpace ℝ ι → ℝ := fun u ↦ Real.exp (-‖u‖ ^ 2 / 2)
  have hf_meas : Measurable f := (Real.continuous_exp.comp (by fun_prop)).measurable
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hmass : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) Set.univ = 1 :=
    measure_univ
  rw [TauCeti.Probability.stdGaussian_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hmass
  have hlint : ∫⁻ u : EuclideanSpace ℝ ι, ENNReal.ofReal (c * f u) =
      ENNReal.ofReal c * ∫⁻ u : EuclideanSpace ℝ ι, ENNReal.ofReal (f u) := by
    have hmul : ∀ u : EuclideanSpace ℝ ι,
        ENNReal.ofReal (c * f u) = ENNReal.ofReal c * ENNReal.ofReal (f u) :=
      fun u ↦ ENNReal.ofReal_mul hc_pos.le
    simp_rw [hmul]
    exact lintegral_const_mul _ hf_meas.ennreal_ofReal
  rw [hlint] at hmass
  have hofReal_c_ne : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc_pos
  have hofReal_c_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlint_f : ∫⁻ u : EuclideanSpace ℝ ι, ENNReal.ofReal (f u) =
      ENNReal.ofReal ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2)) := by
    have hmul_c : ENNReal.ofReal c * ENNReal.ofReal ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2)) =
        1 := by
      rw [← ENNReal.ofReal_mul hc_pos.le]
      have hpow : c * (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) = 1 := by
        simp only [c, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]
        have hexp : -(Fintype.card ι : ℝ) / 2 + (Fintype.card ι : ℝ) / 2 = 0 := by ring
        rw [hexp, Real.rpow_zero]
      rw [hpow, ENNReal.ofReal_one]
    rw [mul_comm (ENNReal.ofReal c)] at hmass hmul_c
    exact (ENNReal.mul_left_inj hofReal_c_ne hofReal_c_top).mp (hmass.trans hmul_c.symm)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun u ↦ (Real.exp_pos _).le)
    hf_meas.aestronglyMeasurable, hlint_f, ENNReal.toReal_ofReal (by positivity)]

/-- Gaussian integral for an arbitrary positive-definite real matrix $A$:
$\int_{\mathbb{R}^\iota} \exp(-\frac{\beta}{2}\langle g, A g\rangle)\,dg
= (2\pi / \beta)^{|\iota|/2} (\det A)^{-1/2}$. -/
theorem integral_exp_neg_inner_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {β : ℝ} (hβ : 0 < β) :
    ∫ g : EuclideanSpace ℝ ι, Real.exp (-(β / 2) * ⟪g, A.toEuclideanLin g⟫) =
      (2 * Real.pi / β) ^ ((Fintype.card ι : ℝ) / 2) * (Real.sqrt A.det)⁻¹ := by
  let R := CFC.sqrt A
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hdet_R : R.det = Real.sqrt A.det := by simpa using hA.posSemidef.det_sqrt
  have hdet_R_pos : 0 < R.det := by rw [hdet_R]; exact Real.sqrt_pos.mpr hA.det_pos
  let S : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    (Real.sqrt β • R).toEuclideanLin
  have hS_det : LinearMap.det S = (Real.sqrt β) ^ Fintype.card ι * R.det := by
    dsimp only [S]
    rw [LinearMap.det_toLpLin, Matrix.det_smul]
  have hS_det_ne : LinearMap.det S ≠ 0 := by
    rw [hS_det]
    exact mul_ne_zero (pow_ne_zero _ (Real.sqrt_ne_zero'.mpr hβ)) hdet_R_pos.ne'
  have hS_norm : ∀ g : EuclideanSpace ℝ ι, ‖S g‖ ^ 2 = β * ⟪g, A.toEuclideanLin g⟫ := by
    intro g
    have hR_herm : Rᴴ = R := hR_psd.isHermitian.eq
    have hconj : (Real.sqrt β • R)ᴴ * (1 : Matrix ι ι ℝ) * (Real.sqrt β • R) = β • A := by
      rw [Matrix.conjTranspose_smul, star_trivial, hR_herm, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hβ.le, hRR]
    calc ‖S g‖ ^ 2 = ⟪S g, (1 : Matrix ι ι ℝ).toEuclideanLin (S g)⟫ := by
          rw [← real_inner_self_eq_norm_sq]
          simp
      _ = ⟪g, ((Real.sqrt β • R)ᴴ * 1 * (Real.sqrt β • R)).toEuclideanLin g⟫ :=
          Matrix.inner_toEuclideanLin_toEuclideanLin (Real.sqrt β • R) 1 g
      _ = β * ⟪g, A.toEuclideanLin g⟫ := by
          rw [hconj, ← Matrix.toEuclideanCLM_apply (β • A) g, map_smul,
            smul_apply, Matrix.toEuclideanCLM_apply, real_inner_smul_right]
  have hrewrite : (fun g : EuclideanSpace ℝ ι ↦ Real.exp (-(β / 2) * ⟪g, A.toEuclideanLin g⟫)) =
      fun g ↦ Real.exp (-‖S g‖ ^ 2 / 2) := by
    ext g
    rw [hS_norm g]
    ring_nf
  rw [hrewrite]
  have hS_cont : Continuous S := S.continuous_of_finiteDimensional
  have hf_meas : AEStronglyMeasurable (fun u : EuclideanSpace ℝ ι ↦ Real.exp (-‖u‖ ^ 2 / 2))
      (Measure.map S volume) :=
    (Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
  have hmap_int : ∫ g : EuclideanSpace ℝ ι, Real.exp (-‖S g‖ ^ 2 / 2) ∂volume =
      ∫ u : EuclideanSpace ℝ ι, Real.exp (-‖u‖ ^ 2 / 2) ∂(Measure.map S volume) :=
    (MeasureTheory.integral_map hS_cont.measurable.aemeasurable hf_meas).symm
  rw [hmap_int, MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar volume hS_det_ne,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
    integral_exp_neg_norm_sq_half ι]
  have hdet_pos : 0 < LinearMap.det S := by
    rw [hS_det]
    exact mul_pos (pow_pos (Real.sqrt_pos.mpr hβ) _) hdet_R_pos
  have hsqrt_pow : ((Real.sqrt β) ^ Fintype.card ι)⁻¹ = (β ^ ((Fintype.card ι : ℝ) / 2))⁻¹ := by
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    ring_nf
  rw [abs_of_pos (inv_pos.mpr hdet_pos), hS_det, hdet_R, mul_inv, hsqrt_pow,
    Real.div_rpow (by positivity) hβ.le, div_eq_mul_inv]
  ring

/-- **Exact Partition Function Formula (`GaussianCircle21SPARevision.tex:1734-1736`)**: for a
symmetric circulant stochastic transition matrix $P$ with real eigenvalues $(\rho_r)$,
$0 < \alpha < 1$, and $\beta > 0$, $Z = (2\pi / \beta)^{q^d / 2} J$. -/
theorem partitionFunction_eq {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℝ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_symm : P.IsSymm) (hP_stoch : ProbabilityTheory.IsStochasticMatrix P)
    (hP : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y = (P x y : ℂ))
    (hρ : ∀ r, |ρ r| ≤ 1) {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    partitionFunction P α β = (2 * Real.pi / β) ^ ((q : ℝ) ^ d / 2) * jacobianFactor ρ α := by
  have hpos := precisionMatrix_posDef hP_symm hP_stoch hα0 hα1
  have hrew : partitionFunction P α β =
      ∫ g : EuclideanSpace ℝ (Fin d → ZMod q),
        Real.exp (-(β / 2) * ⟪g, (precisionMatrix P α).toEuclideanLin g⟫) := by
    rw [partitionFunction_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only
    rw [hamiltonianReal_apply]
    ring_nf
  rw [hrew, integral_exp_neg_inner_posDef hpos hβ]
  have hcard : (Fintype.card (Fin d → ZMod q) : ℝ) = (q : ℝ) ^ d := by
    simp [Fintype.card_fin, ZMod.card]
  rw [hcard]
  congr 1
  have hdet_eq : (precisionMatrix P α).det =
      (α⁻¹) ^ (q ^ d) * ∏ r : Fin d → ZMod q, (1 - α * ρ r) := by
    rw [det_precisionMatrix ρ P hP hα0.ne']
    have hfac : ∀ r : Fin d → ZMod q, α⁻¹ - ρ r = α⁻¹ * (1 - α * ρ r) := fun r ↦ by
      field_simp [hα0.ne']
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have h1_nn : ∀ r : Fin d → ZMod q, 0 ≤ 1 - α * ρ r := fun r ↦ by
    have hle : α * ρ r ≤ α := mul_le_of_le_one_right hα0.le (abs_le.mp (hρ r)).2
    linarith
  rw [hdet_eq, Real.sqrt_mul (pow_nonneg (inv_nonneg.mpr hα0.le) _),
    Real.sqrt_prod _ (fun r _ ↦ h1_nn r), mul_inv, inv_pow, Real.sqrt_inv, inv_inv,
    jacobianFactor_def, ← Finset.prod_inv_distrib]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hα0.le]
  push_cast
  ring_nf

/-- Strict positivity of `partitionFunction P α β` for any symmetric stochastic matrix $P$,
$0 < \alpha < 1$, and $\beta > 0$. -/
theorem partitionFunction_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP_symm : P.IsSymm)
    (hP_stoch : ProbabilityTheory.IsStochasticMatrix P)
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    0 < partitionFunction P α β := by
  have hpos := precisionMatrix_posDef hP_symm hP_stoch hα0 hα1
  have hrew : partitionFunction P α β =
      ∫ g : EuclideanSpace ℝ ι,
        Real.exp (-(β / 2) * ⟪g, (precisionMatrix P α).toEuclideanLin g⟫) := by
    rw [partitionFunction_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only
    rw [hamiltonianReal_apply]
    ring_nf
  rw [hrew, integral_exp_neg_inner_posDef hpos hβ]
  have hdet := hpos.det_pos
  positivity

/-! ### 4. Multinomial Grouping of `log Z` (`mult:133`) -/

private lemma prod_zmod_ne_zero_local {q : ℕ} [NeZero q] {M : Type*} [CommMonoid M]
    (f : ZMod q → M) :
    ∏ j : ZMod q, f j = f 0 * ∏ k : {k : ZMod q // k ≠ 0}, f k.1 := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  congr 1
  refine Finset.prod_bij
    (fun (j : ZMod q) hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : {k : ZMod q // k ≠ 0}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Combinatorial identity $\binom{d}{|l|}\binom{|l|}{l} = \binom{d}{l^+}$ relating the
nonzero-count multiplicity to the multinomial coefficient on `extendZero d l`
(`GaussianCircle21SPARevision.tex:1739, 1757-1762`). -/
theorem choose_mul_multinomial_eq_multinomial_extendZero {q d : ℕ} [NeZero q]
    {l : {k : ZMod q // k ≠ 0} → ℕ} (hl : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d) :
    Nat.choose d (∑ k : {k : ZMod q // k ≠ 0}, l k) * Nat.multinomial Finset.univ l =
      Nat.multinomial Finset.univ (extendZero d l) := by
  let s := ∑ k : {k : ZMod q // k ≠ 0}, l k
  let D := (d - s).factorial * ∏ k : {k : ZMod q // k ≠ 0}, (l k).factorial
  have hD_pos : 0 < D :=
    mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun k _ ↦ Nat.factorial_pos _)
  have hchoose := Nat.choose_mul_factorial_mul_factorial hl
  have hmult_l := Nat.multinomial_spec Finset.univ l
  have hL : (Nat.choose d s * Nat.multinomial Finset.univ l) * D = d.factorial := by
    calc (Nat.choose d s * Nat.multinomial Finset.univ l) * D
        = Nat.choose d s * (Nat.multinomial Finset.univ l *
            ∏ k : {k : ZMod q // k ≠ 0}, (l k).factorial) * (d - s).factorial := by
          dsimp only [D]; ring
      _ = Nat.choose d s * s.factorial * (d - s).factorial := by
          rw [mul_comm (Nat.multinomial Finset.univ l), hmult_l]
      _ = d.factorial := hchoose
  have hprod_ext : (∏ j : ZMod q, (extendZero d l j).factorial) = D := by
    rw [prod_zmod_ne_zero_local, extendZero_zero]
    congr 1
    exact Finset.prod_congr rfl fun k _ ↦ by rw [extendZero_of_ne_zero d l k.2]
  have hmult_ext := Nat.multinomial_spec Finset.univ (extendZero d l)
  rw [sum_extendZero hl, hprod_ext, mul_comm] at hmult_ext
  exact Nat.eq_of_mul_eq_mul_right hD_pos (hL.trans hmult_ext.symm)

/-- **Multinomial grouping (`\label{mult:133}`, `GaussianCircle21SPARevision.tex:1759-1768`)**:
$-\frac{1}{2} \sum_{|l| \le d} \binom{d}{|l|}\binom{|l|}{l} q^{-d} \log(1 - \alpha \kappa_l)
= -\frac{1}{2} \sum_{l^+ \in \mathcal{P}_{d,q}} \mathfrak{p}(l^+; d) \log(1 - \alpha \kappa_l)$. -/
theorem neg_half_avg_log_eq_multinomial {q : ℕ} (d : ℕ) [NeZero q] (α : ℝ)
    (κ : ({k : ZMod q // k ≠ 0} → ℕ) → ℝ) :
    (-1 / 2 : ℝ) * (q : ℝ)⁻¹ ^ d *
        ∑ l ∈ nonzeroCountSet q d,
          ((Nat.choose d (∑ k : {k : ZMod q // k ≠ 0}, l k) *
            Nat.multinomial Finset.univ l : ℕ) : ℝ) * Real.log (1 - α * κ l) =
      (-1 / 2 : ℝ) * ∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
        uniformMultinomialProb q d lPlus * Real.log (1 - α * κ (restrictNonzero lPlus)) := by
  rw [mul_assoc (-1 / 2 : ℝ), Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun l _ ↦ extendZero d l)
    (fun l hl ↦ extendZero_mem_piAntidiag ((mem_nonzeroCountSet_iff l).mp hl))
    (fun a _ b _ heq ↦ by
      rw [← restrictNonzero_extendZero d a, heq, restrictNonzero_extendZero])
    (fun lPlus hlPlus ↦ ⟨restrictNonzero lPlus,
      (mem_nonzeroCountSet_iff _).mpr
        (sum_restrictNonzero_le ((mem_piAntidiag_univ_iff lPlus d).mp hlPlus)),
      extendZero_restrictNonzero ((mem_piAntidiag_univ_iff lPlus d).mp hlPlus)⟩)
    (fun l hl ↦ ?_)
  have hl_le : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d := (mem_nonzeroCountSet_iff l).mp hl
  rw [choose_mul_multinomial_eq_multinomial_extendZero hl_le, restrictNonzero_extendZero,
    uniformMultinomialProb_def, inv_pow, div_eq_inv_mul]
  ring

/-- Expression of $\frac{2}{q^d} \log Z$ as $\log(2\pi\alpha/\beta)$ minus the uniform
multinomial expectation of $\log(1 - \alpha \kappa_l)$ for any real grouped eigenvalues
$\rho_r = \kappa_{r^-}$. -/
theorem two_div_q_pow_log_partitionFunction_eq_of_grouped {q d : ℕ} [NeZero q]
    (κ : ({k : ZMod q // k ≠ 0} → ℕ) → ℝ)
    (ρ : (Fin d → ZMod q) → ℝ)
    (hρ_group : ∀ r : Fin d → ZMod q, ρ r = κ (nonzeroCounts r))
    (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_symm : P.IsSymm) (hP_stoch : ProbabilityTheory.IsStochasticMatrix P)
    (hP : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y = (P x y : ℂ))
    (hρ : ∀ r, |ρ r| ≤ 1) {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    (2 / (q : ℝ) ^ d) * Real.log (partitionFunction P α β) =
      Real.log (2 * Real.pi * α / β) -
        ∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
          uniformMultinomialProb q d lPlus * Real.log (1 - α * κ (restrictNonzero lPlus)) := by
  have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) d
  have h1αr_pos : ∀ r : Fin d → ZMod q, 0 < 1 - α * ρ r := fun r ↦ by
    have hle : α * ρ r ≤ α := mul_le_of_le_one_right hα0.le (abs_le.mp (hρ r)).2
    linarith
  have hprod_pos : 0 < ∏ r : Fin d → ZMod q, (Real.sqrt (1 - α * ρ r))⁻¹ :=
    Finset.prod_pos fun r _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr (h1αr_pos r))
  have hjac_pos : 0 < jacobianFactor ρ α := by
    rw [jacobianFactor_def]
    exact mul_pos (Real.rpow_pos_of_pos hα0 _) hprod_pos
  have hjac : Real.log (jacobianFactor ρ α) =
      ((q : ℝ) ^ d / 2) * Real.log α -
        (1 / 2 : ℝ) * ∑ r : Fin d → ZMod q, Real.log (1 - α * ρ r) := by
    rw [jacobianFactor_def, Real.log_mul (Real.rpow_pos_of_pos hα0 _).ne' hprod_pos.ne',
      Real.log_rpow hα0, Real.log_prod fun r _ ↦
        (inv_pos.mpr (Real.sqrt_pos.mpr (h1αr_pos r))).ne']
    simp_rw [Real.log_inv, Real.log_sqrt (h1αr_pos _).le, Finset.sum_neg_distrib,
      ← Finset.sum_div]
    ring
  have hZ : Real.log (partitionFunction P α β) =
      ((q : ℝ) ^ d / 2) * Real.log (2 * Real.pi * α / β) -
        (1 / 2 : ℝ) * ∑ r : Fin d → ZMod q, Real.log (1 - α * ρ r) := by
    rw [partitionFunction_eq ρ P hP_symm hP_stoch hP hρ hα0 hα1 hβ,
      Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' hjac_pos.ne',
      Real.log_rpow (by positivity), hjac]
    have hlog_mul : Real.log (2 * Real.pi / β) + Real.log α =
        Real.log (2 * Real.pi * α / β) := by
      rw [← Real.log_mul (by positivity) hα0.ne', div_mul_eq_mul_div]
    rw [← hlog_mul]
    ring
  have hgroup_sum : ∑ r : Fin d → ZMod q, Real.log (1 - α * ρ r) =
      ∑ l ∈ nonzeroCountSet q d,
        (Nat.multinomial Finset.univ (extendZero d l) : ℝ) * Real.log (1 - α * κ l) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := nonzeroCounts) (t := nonzeroCountSet q d)
      (fun r _ ↦ (mem_nonzeroCountSet_iff (nonzeroCounts r)).mpr (sum_nonzeroCounts_le r))]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_le : ∑ k : {k : ZMod q // k ≠ 0}, l k ≤ d := (mem_nonzeroCountSet_iff l).mp hl
    have hcongr : ∑ r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l),
          Real.log (1 - α * ρ r) =
        ∑ _r ∈ Finset.univ.filter (fun r : Fin d → ZMod q ↦ nonzeroCounts r = l),
          Real.log (1 - α * κ l) := Finset.sum_congr rfl fun r hr ↦ by
      rw [hρ_group r, (Finset.mem_filter.mp hr).2]
    rw [hcongr, Finset.sum_const, card_fiber_nonzeroCounts hl_le, nsmul_eq_mul]
  have hmult_eq : (q : ℝ)⁻¹ ^ d * ∑ r : Fin d → ZMod q, Real.log (1 - α * ρ r) =
      ∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
        uniformMultinomialProb q d lPlus * Real.log (1 - α * κ (restrictNonzero lPlus)) := by
    have hneg := neg_half_avg_log_eq_multinomial d α κ
    have hrewrite :
        (-1 / 2 : ℝ) * (q : ℝ)⁻¹ ^ d * ∑ r : Fin d → ZMod q, Real.log (1 - α * ρ r) =
          (-1 / 2 : ℝ) * (q : ℝ)⁻¹ ^ d * ∑ l ∈ nonzeroCountSet q d,
            ((Nat.choose d (∑ k : {k : ZMod q // k ≠ 0}, l k) *
              Nat.multinomial Finset.univ l : ℕ) : ℝ) * Real.log (1 - α * κ l) := by
      rw [hgroup_sum]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [choose_mul_multinomial_eq_multinomial_extendZero ((mem_nonzeroCountSet_iff l).mp hl)]
    linarith [hneg, hrewrite]
  rw [hZ, mul_sub]
  have hfirst : (2 / (q : ℝ) ^ d) * (((q : ℝ) ^ d / 2) * Real.log (2 * Real.pi * α / β)) =
      Real.log (2 * Real.pi * α / β) := by
    field_simp [hqd_pos.ne']
  have hsecond : (2 / (q : ℝ) ^ d) * ((1 / 2 : ℝ) * ∑ r : Fin d → ZMod q, Real.log (1 - α * ρ r)) =
      (q : ℝ)⁻¹ ^ d * ∑ r : Fin d → ZMod q, Real.log (1 - α * ρ r) := by
    rw [inv_pow]
    field_simp [hqd_pos.ne']
  rw [hfirst, hsecond, hmult_eq]

/-- Expression of $\frac{2}{q^d} \log Z$ in terms of the exchangeable grouped eigenvalues
`groupedEigenval p` (`\label{kappa:00}`,
`GaussianCircle21SPARevision.tex:1738-1768`). -/
theorem two_div_q_pow_log_partitionFunction_eq {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ} (hp : IsExchangeableProbDist q d p)
    (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_symm : P.IsSymm) (hP_stoch : ProbabilityTheory.IsStochasticMatrix P)
    (hP_eq : ∀ x y, P x y = p (y - x))
    (hρ_real : ∀ r : Fin d → ZMod q, (charFuncZMod p r).im = 0)
    {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) :
    (2 / (q : ℝ) ^ d) * Real.log (partitionFunction P α β) =
      Real.log (2 * Real.pi * α / β) -
        ∑ lPlus ∈ Finset.piAntidiag Finset.univ d,
          uniformMultinomialProb q d lPlus *
            Real.log (1 - α * (groupedEigenval p (restrictNonzero lPlus)).re) := by
  let κ : ({k : ZMod q // k ≠ 0} → ℕ) → ℝ := fun l ↦ (groupedEigenval p l).re
  let ρ : (Fin d → ZMod q) → ℝ := fun r ↦ (charFuncZMod p r).re
  have hρC : ∀ r : Fin d → ZMod q, (ρ r : ℂ) = charFuncZMod p r :=
    fun r ↦ Complex.ext rfl (hρ_real r).symm
  have hρ_group : ∀ r : Fin d → ZMod q, ρ r = κ (nonzeroCounts r) := fun r ↦ by
    dsimp only [ρ, κ]
    rw [charFuncZMod_eq_groupedEigenval hp r]
  have hP_circ : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y = (P x y : ℂ) := fun x y ↦ by
    have hfun : (fun r ↦ (ρ r : ℂ)) = charFuncZMod p := funext hρC
    rw [hfun, circulantKernel_of_charFuncZMod p x y, hP_eq x y]
  have hρ_abs : ∀ r : Fin d → ZMod q, |ρ r| ≤ 1 := fun r ↦ by
    have hp_dist := ProbabilityTheory.isProbDist_iff.mp hp.isProbDist
    have hnorm : ‖charFuncZMod p r‖ ≤ 1 := by
      rw [charFuncZMod_def]
      calc ‖∑ v : Fin d → ZMod q, (p v : ℂ) * rootOfUnityPow q (innerZMod v r)‖
          ≤ ∑ v : Fin d → ZMod q, ‖(p v : ℂ) * rootOfUnityPow q (innerZMod v r)‖ :=
            norm_sum_le _ _
        _ = ∑ v : Fin d → ZMod q, p v := Finset.sum_congr rfl fun v _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_dist.1 v),
              norm_rootOfUnityPow, mul_one]
        _ = 1 := hp_dist.2
    calc |ρ r| = ‖(ρ r : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖charFuncZMod p r‖ := by rw [hρC r]
      _ ≤ 1 := hnorm
  exact two_div_q_pow_log_partitionFunction_eq_of_grouped κ ρ hρ_group P hP_symm hP_stoch
    hP_circ hρ_abs hα0 hα1 hβ

/-! ### 5. Unconditional Non-Vacuity Witness -/

/-- Unconditional non-vacuous witness verifying `hamiltonian_eq_hartley` and
`norm_det_spectralTransform` on $q = 3$, $d = 1$, $\alpha = 1/2$, and the uniform transition
matrix $P_{xy} = 1/3$. -/
theorem hamiltonian_hartley_witness :
    let q : ℕ := 3; let d : ℕ := 1; let α : ℝ := 1 / 2
    let ρ : (Fin d → ZMod q) → ℝ := fun r ↦ if r = 0 then 1 else 0
    let P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ := Matrix.of fun _ _ ↦ (1 / 3 : ℝ)
    let gMode : (Fin d → ZMod q) → ℝ := fun _ ↦ 1
    ((1 / (2 * α)) * ∑ x : Fin d → ZMod q, ∑ y : Fin d → ZMod q,
        greenInvMatrix P α x y * scaledHartleyField α ρ gMode x *
          scaledHartleyField α ρ gMode y =
      (1 / 2 : ℝ) * ∑ r : Fin d → ZMod q, gMode r ^ 2) ∧
    |(hartleyTransformMatrix q d *
        Matrix.diagonal (fun r ↦ (Real.sqrt (α⁻¹ - ρ r))⁻¹)).det| =
      jacobianFactor ρ α := by
  intro q d α ρ P gMode
  have hP_symm : P.IsSymm := by ext x y; rfl
  have hP : ∀ x y, circulantKernel (fun r ↦ (ρ r : ℂ)) x y = (P x y : ℂ) := fun x y ↦ by
    rw [circulantKernel_def, Finset.sum_eq_single 0]
    · simp [ρ, P, q, d]
    · intro r _ hr; simp [ρ, hr]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hρ : ∀ r, |ρ r| ≤ 1 := fun r ↦ by dsimp only [ρ]; split_ifs <;> norm_num
  exact ⟨hamiltonian_eq_hartley ρ P hP_symm hP hρ (by norm_num) (by norm_num) gMode,
    norm_det_spectralTransform ρ hρ (by norm_num) (by norm_num)⟩

end

end Papers.arxiv_2602_19469
