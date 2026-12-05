module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guodong Sun, Samir M. Perlaza, Philippe
   Mary, Jean-Marie Gorce, "VLSF Decoding with Reliability Guarantees over Correlated
   Noncoherent Fading Channels", arXiv:2604.16062 (v1), https://arxiv.org/abs/2604.16062.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Sum

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# First-Order Gauss–Markov Fading Process and Kac–Murdock–Szegő Covariance

This module formalizes the first-order Gauss–Markov fading process and its Kac–Murdock–Szegő
Toeplitz covariance structure from Section 2 (`\label{sec:model}`) of `arXiv:2604.16062v1`:

1. **First-order Gauss–Markov recursion (`\label{eq:gauss-markov}`)**:
   the stationary scalar recursion $H_k = \rho H_{k-1} + \sqrt{1 - \rho^2}\, W_k$ with marginal
   law $\mathcal{N}(0, 1)$.
2. **Kac–Murdock–Szegő covariance matrix and precision factorization (`\label{eq:def_PH}`)**:
   the Toeplitz matrix $(\Sigma_{H^n})_{i j} = \rho^{\lvert i - j\rvert}$, its exact innovation
   Cholesky factorization $\Sigma_{H^n} = L_n^{-1} \Delta_n (L_n^{-1})^\top$, positive
   semidefiniteness for $\rho \in [0, 1]$, positive definiteness and explicit tridiagonal precision
   matrix $\Sigma_{H^n}^{-1} = L_n^\top \Delta_n^{-1} L_n$ for $\rho \in [0, 1)$, exact
   determinant $\det \Sigma_{H^n} = (1 - \rho^2)^{n - 1}$, exact traces
   $\mathrm{tr}(\Sigma_{H^n}) = n$ and
   $\mathrm{tr}(\Sigma_{H^n}^{-1}) = \frac{n + (n - 2) \rho^2}{1 - \rho^2}$, and the joint
   Gaussian fading measure $P_{H^n} = \mathcal{N}(0, \Sigma_{H^n})$.

## Main declarations

* `Papers.«arxiv-2604.16062».gaussMarkovStep`, `Papers.«arxiv-2604.16062».gaussMarkovSeq`,
  `Papers.«arxiv-2604.16062».gaussianReal_map_gaussMarkovStep`: first-order Gauss–Markov recursion
  and stationary $\mathcal{N}(0, 1)$ marginal invariance.
* `Papers.«arxiv-2604.16062».fadingCovMatrix`, `Papers.«arxiv-2604.16062».fadingUnitLower`,
  `Papers.«arxiv-2604.16062».fadingUnitLowerInv`, `Papers.«arxiv-2604.16062».fadingInnovDiag`,
  `Papers.«arxiv-2604.16062».fadingCovMatrix_eq_cholesky`,
  `Papers.«arxiv-2604.16062».det_fadingCovMatrix`,
  `Papers.«arxiv-2604.16062».posSemidef_fadingCovMatrix`,
  `Papers.«arxiv-2604.16062».posDef_fadingCovMatrix`,
  `Papers.«arxiv-2604.16062».inv_fadingCovMatrix`,
  `Papers.«arxiv-2604.16062».trace_fadingCovMatrix`,
  `Papers.«arxiv-2604.16062».trace_inv_fadingCovMatrix`,
  `Papers.«arxiv-2604.16062».fadingMeasure`,
  `Papers.«arxiv-2604.16062».fadingDensity`: Kac–Murdock–Szegő covariance, precision, and joint
  Gaussian fading measure $P_{H^n} = \mathcal{N}(0, \Sigma_{H^n})$.

## Source correspondence

* `\label{eq:gauss-markov}` in `2_VLSF_decoder.tex`.
* `\label{eq:def_PH}` in `2_VLSF_decoder.tex`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_16062

/-! ### 1. First-order Gauss–Markov fading process and stationary marginal law -/

section GaussMarkov

/-- Single-step first-order Gauss–Markov transition
$H_k = \rho H_{k-1} + \sqrt{1 - \rho^2}\, W_k$. -/
def gaussMarkovStep (ρ hPrev w : ℝ) : ℝ :=
  ρ * hPrev + Real.sqrt (1 - ρ ^ 2) * w

/-- Definitional unfolding of `gaussMarkovStep`. -/
theorem gaussMarkovStep_def (ρ hPrev w : ℝ) :
    gaussMarkovStep ρ hPrev w = ρ * hPrev + Real.sqrt (1 - ρ ^ 2) * w :=
  rfl

/-- Sample-path sequence $H_k$ of the first-order Gauss–Markov fading process driven by an
innovation sequence $w : \mathbb{N} \to \mathbb{R}$, initialized at $H_0 = w_0$. -/
def gaussMarkovSeq (ρ : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w 0
  | k + 1 => gaussMarkovStep ρ (gaussMarkovSeq ρ w k) (w (k + 1))

/-- Initialization $H_0 = w_0$ of `gaussMarkovSeq`. -/
@[simp, grind =]
theorem gaussMarkovSeq_zero (ρ : ℝ) (w : ℕ → ℝ) :
    gaussMarkovSeq ρ w 0 = w 0 :=
  rfl

/-- Recursive transition $H_{k+1} = \rho H_k + \sqrt{1 - \rho^2}\, W_{k+1}$ of
`gaussMarkovSeq`. -/
@[simp, grind =]
theorem gaussMarkovSeq_succ (ρ : ℝ) (w : ℕ → ℝ) (k : ℕ) :
    gaussMarkovSeq ρ w (k + 1) =
      ρ * gaussMarkovSeq ρ w k + Real.sqrt (1 - ρ ^ 2) * w (k + 1) :=
  rfl

/-- For $\rho \in [0, 1]$, the Gauss–Markov step preserves the standard normal marginal law
$\mathcal{N}(0, 1)$ when $H_{k-1} \sim \mathcal{N}(0, 1)$ and $W_k \sim \mathcal{N}(0, 1)$ are
independent. -/
theorem gaussianReal_map_gaussMarkovStep {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ gaussMarkovStep ρ p.1 p.2) =
      gaussianReal 0 1 := by
  have hsq : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hab : ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt hsq]
    ring
  exact gaussianReal_map_linear_combination ρ (Real.sqrt (1 - ρ ^ 2)) hab

end GaussMarkov

/-! ### 2. Kac–Murdock–Szegő Toeplitz covariance matrix and innovation factorization -/

section FadingCovariance

/-- The $n \times n$ Kac–Murdock–Szegő (Toeplitz) fading covariance matrix $\Sigma_{H^n}$ with
entries $(\Sigma_{H^n})_{i j} = \rho^{\lvert i - j\rvert}$. -/
def fadingCovMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ))

/-- Definitional unfolding of `fadingCovMatrix`. -/
theorem fadingCovMatrix_def (n : ℕ) (ρ : ℝ) :
    fadingCovMatrix n ρ =
      Matrix.of fun i j : Fin n ↦ ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) :=
  rfl

/-- Entrywise evaluation of `fadingCovMatrix`. -/
@[simp, grind =]
theorem fadingCovMatrix_apply {n : ℕ} (ρ : ℝ) (i j : Fin n) :
    fadingCovMatrix n ρ i j = ρ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) :=
  rfl

/-- Diagonal entries of `fadingCovMatrix` are equal to $1$. -/
theorem fadingCovMatrix_apply_self {n : ℕ} (ρ : ℝ) (i : Fin n) :
    fadingCovMatrix n ρ i i = 1 := by
  simp [fadingCovMatrix_apply]

/-- The trace of the Kac–Murdock–Szegő fading covariance matrix $\Sigma_{H^n}$ is $n$. -/
@[simp]
theorem trace_fadingCovMatrix (n : ℕ) (ρ : ℝ) :
    (fadingCovMatrix n ρ).trace = (n : ℝ) := by
  rw [Matrix.trace]
  simp

/-- `fadingCovMatrix` is symmetric. -/
theorem isSymm_fadingCovMatrix (n : ℕ) (ρ : ℝ) :
    (fadingCovMatrix n ρ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fadingCovMatrix_apply]
  rw [← Int.natAbs_neg ((j : ℤ) - (i : ℤ)), neg_sub]

/-- `fadingCovMatrix` is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_fadingCovMatrix (n : ℕ) (ρ : ℝ) :
    (fadingCovMatrix n ρ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_fadingCovMatrix n ρ

/-- The transpose of `fadingCovMatrix` equals itself. -/
@[simp]
theorem transpose_fadingCovMatrix (n : ℕ) (ρ : ℝ) :
    (fadingCovMatrix n ρ)ᵀ = fadingCovMatrix n ρ :=
  isSymm_fadingCovMatrix n ρ

/-- At $\rho = 0$, the fading covariance matrix $\Sigma_{H^n}$ is the identity matrix $I_n$. -/
@[simp]
theorem fadingCovMatrix_zero (n : ℕ) :
    fadingCovMatrix n 0 = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 := by
      rw [ne_eq, Int.natAbs_eq_zero, sub_eq_zero]
      exact fun h ↦ hij (Fin.ext (Int.ofNat.inj h))
    simp [fadingCovMatrix_apply, hij, zero_pow hne]

/-- The unit lower bidiagonal innovation filter matrix $L_n$ with $1$ on the diagonal, $-\rho$ on
the first subdiagonal $(k+1, k)$, and $0$ elsewhere. -/
def fadingUnitLower (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if i = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then -ρ else 0

/-- Entrywise evaluation of `fadingUnitLower`. -/
@[simp, grind =]
theorem fadingUnitLower_apply {n : ℕ} (ρ : ℝ) (i j : Fin n) :
    fadingUnitLower n ρ i j =
      if i = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then -ρ else 0 :=
  rfl

/-- `fadingUnitLower` is lower triangular (`IsLowerTriangular`). -/
theorem isLowerTriangular_fadingUnitLower (n : ℕ) (ρ : ℝ) :
    (fadingUnitLower n ρ).IsLowerTriangular := by
  intro i j hij
  have hij_nat : (i : ℕ) < (j : ℕ) := hij
  have hne : i ≠ j := ne_of_lt hij
  have hsucc : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
  simp [fadingUnitLower_apply, hne, hsucc]

/-- The determinant of `fadingUnitLower` is $1$. -/
@[simp]
theorem det_fadingUnitLower (n : ℕ) (ρ : ℝ) :
    (fadingUnitLower n ρ).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_fadingUnitLower n ρ)]
  exact Finset.prod_eq_one fun i _ ↦ by simp

/-- The unit lower triangular inverse $L_n^{-1}$ with entries $\rho^{i - j}$ for $j \le i$ and
$0$ for $j > i$. -/
def fadingUnitLowerInv (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if (j : ℕ) ≤ (i : ℕ) then ρ ^ ((i : ℕ) - (j : ℕ)) else 0

/-- Entrywise evaluation of `fadingUnitLowerInv`. -/
@[simp, grind =]
theorem fadingUnitLowerInv_apply {n : ℕ} (ρ : ℝ) (i j : Fin n) :
    fadingUnitLowerInv n ρ i j =
      if (j : ℕ) ≤ (i : ℕ) then ρ ^ ((i : ℕ) - (j : ℕ)) else 0 :=
  rfl

/-- `fadingUnitLowerInv` is lower triangular (`IsLowerTriangular`). -/
theorem isLowerTriangular_fadingUnitLowerInv (n : ℕ) (ρ : ℝ) :
    (fadingUnitLowerInv n ρ).IsLowerTriangular := by
  intro i j hij
  have hij_lt : (i : ℕ) < (j : ℕ) := hij
  have hij_nat : ¬ ((j : ℕ) ≤ (i : ℕ)) := not_le.mpr hij_lt
  simp [fadingUnitLowerInv_apply, hij_nat]

/-- The determinant of `fadingUnitLowerInv` is $1$. -/
@[simp]
theorem det_fadingUnitLowerInv (n : ℕ) (ρ : ℝ) :
    (fadingUnitLowerInv n ρ).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_fadingUnitLowerInv n ρ)]
  exact Finset.prod_eq_one fun i _ ↦ by simp

/-- `fadingUnitLower n ρ * fadingUnitLowerInv n ρ = 1`. -/
@[simp]
theorem fadingUnitLower_mul_fadingUnitLowerInv (n : ℕ) (ρ : ℝ) :
    fadingUnitLower n ρ * fadingUnitLowerInv n ρ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
  · have hne : i ≠ j := fun h ↦ by omega
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : (i : ℕ) < (k : ℕ)
    · have hk1 : i ≠ k := fun h ↦ by omega
      have hk2 : (i : ℕ) ≠ (k : ℕ) + 1 := by omega
      simp [fadingUnitLower_apply, hk1, hk2]
    · have hkj : ¬ ((j : ℕ) ≤ (k : ℕ)) := by omega
      simp [fadingUnitLowerInv_apply, hkj]
  · have heq : i = j := Fin.ext hij
    subst heq
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hki) with hlt | hgt
      · have hnot : ¬ ((i : ℕ) ≤ (k : ℕ)) := not_le.mpr hlt
        simp [fadingUnitLowerInv_apply, hnot]
      · have hne : i ≠ k := hki.symm
        have hsucc : (i : ℕ) ≠ (k : ℕ) + 1 := by omega
        simp [fadingUnitLower_apply, hne, hsucc]
    · simp
  · have hne : i ≠ j := fun h ↦ by omega
    rw [ite_eq_right hne]
    let iPrev : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    have hiPrev_ne : iPrev ≠ i := by
      intro h
      have := congrArg Fin.val h
      dsimp [iPrev] at this
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hiPrev_ne, Finset.mem_univ iPrev⟩)]
    have hzero : ∑ x ∈ (Finset.univ.erase i).erase iPrev,
        fadingUnitLower n ρ i x * fadingUnitLowerInv n ρ x j = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      have hkiPrev : k ≠ iPrev := (Finset.mem_erase.mp hk).1
      have hsucc : (i : ℕ) ≠ (k : ℕ) + 1 := by
        intro h
        apply hkiPrev
        ext
        dsimp [iPrev]
        omega
      simp [fadingUnitLower_apply, hki.symm, hsucc]
    rw [hzero, add_zero]
    have hle1 : (j : ℕ) ≤ (i : ℕ) := le_of_lt hij
    have hle2 : (j : ℕ) ≤ (iPrev : ℕ) := by
      dsimp [iPrev]
      omega
    have hsucc : (i : ℕ) = (iPrev : ℕ) + 1 := by
      dsimp [iPrev]
      omega
    have hexp : (i : ℕ) - (j : ℕ) = ((iPrev : ℕ) - (j : ℕ)) + 1 := by
      dsimp [iPrev]
      omega
    have hterm1 : fadingUnitLower n ρ i i * fadingUnitLowerInv n ρ i j =
        ρ ^ ((i : ℕ) - (j : ℕ)) := by
      simp [fadingUnitLower_apply, fadingUnitLowerInv_apply, hle1]
    have hterm2 : fadingUnitLower n ρ i iPrev * fadingUnitLowerInv n ρ iPrev j =
        -ρ ^ ((i : ℕ) - (j : ℕ)) := by
      rw [fadingUnitLower_apply, ite_eq_right hiPrev_ne.symm, ite_eq_left hsucc,
        fadingUnitLowerInv_apply, ite_eq_left hle2, hexp, pow_succ']
      ring
    rw [hterm1, hterm2, add_neg_cancel]

/-- `fadingUnitLowerInv n ρ * fadingUnitLower n ρ = 1`. -/
@[simp]
theorem fadingUnitLowerInv_mul_fadingUnitLower (n : ℕ) (ρ : ℝ) :
    fadingUnitLowerInv n ρ * fadingUnitLower n ρ = 1 :=
  mul_eq_one_comm.mp (fadingUnitLower_mul_fadingUnitLowerInv n ρ)

/-- The innovation variance diagonal entries $d_0 = 1$ and $d_k = 1 - \rho^2$ for $k \ge 1$. -/
def fadingInnovDiagEntry (ρ : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 1 else 1 - ρ ^ 2

/-- The $n \times n$ diagonal matrix $\Delta_n = \mathrm{diag}(1, 1 - \rho^2, \dots, 1 - \rho^2)$
of Gauss–Markov innovation variances. -/
def fadingInnovDiag (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ fadingInnovDiagEntry ρ (i : ℕ)

/-- Diagonal entries of `fadingInnovDiag`. -/
@[simp, grind =]
theorem fadingInnovDiag_apply_self {n : ℕ} (ρ : ℝ) (i : Fin n) :
    fadingInnovDiag n ρ i i = if (i : ℕ) = 0 then 1 else 1 - ρ ^ 2 := by
  simp [fadingInnovDiag, fadingInnovDiagEntry]

/-- Off-diagonal entries of `fadingInnovDiag` vanish. -/
theorem fadingInnovDiag_apply_of_ne {n : ℕ} (ρ : ℝ) {i j : Fin n} (hij : i ≠ j) :
    fadingInnovDiag n ρ i j = 0 :=
  Matrix.diagonal_apply_ne _ hij

private lemma telescoping_fading_sum (ρ : ℝ) (a b : ℕ) :
    ρ ^ (a + b) + ∑ k ∈ Finset.range (min a b),
      (1 - ρ ^ 2) * ρ ^ ((a - (k + 1)) + (b - (k + 1))) =
      ρ ^ ((a - min a b) + (b - min a b)) := by
  set m := min a b
  let f : ℕ → ℝ := fun k ↦ ρ ^ ((a - k) + (b - k))
  have hstep : ∀ k ∈ Finset.range m,
      (1 - ρ ^ 2) * ρ ^ ((a - (k + 1)) + (b - (k + 1))) = f (k + 1) - f k := by
    intro k hk
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hm_a : m ≤ a := Nat.min_le_left a b
    have hm_b : m ≤ b := Nat.min_le_right a b
    have hexp : (a - k) + (b - k) = ((a - (k + 1)) + (b - (k + 1))) + 2 := by omega
    dsimp only [f]
    rw [hexp, pow_add]
    ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub]
  dsimp only [f]
  simp

/-- **Cholesky / innovation factorization of the Kac–Murdock–Szegő covariance matrix**:
$\Sigma_{H^n} = L_n^{-1} \Delta_n (L_n^{-1})^\top$. -/
theorem fadingCovMatrix_eq_cholesky (n : ℕ) (ρ : ℝ) :
    fadingCovMatrix n ρ =
      fadingUnitLowerInv n ρ * fadingInnovDiag n ρ * (fadingUnitLowerInv n ρ)ᵀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i
    exact Fin.elim0 i
  ext i j
  rw [Matrix.mul_apply, fadingCovMatrix_apply]
  have hterm : ∀ k : Fin n,
      (fadingUnitLowerInv n ρ * fadingInnovDiag n ρ) i k * (fadingUnitLowerInv n ρ)ᵀ k j =
        if (k : ℕ) ≤ min (i : ℕ) (j : ℕ) then
          fadingInnovDiagEntry ρ (k : ℕ) * ρ ^ (((i : ℕ) - (k : ℕ)) + ((j : ℕ) - (k : ℕ)))
        else 0 := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp only [fadingInnovDiag, Matrix.diagonal_apply_eq, Matrix.transpose_apply,
        fadingUnitLowerInv_apply, Nat.le_min]
      by_cases hki : (k : ℕ) ≤ (i : ℕ)
      · by_cases hkj : (k : ℕ) ≤ (j : ℕ)
        · simp only [hki, hkj, and_self, ↓reduceIte]
          rw [mul_right_comm, ← pow_add, mul_comm]
        · simp [hki, hkj]
      · simp [hki]
    · intro l _ hlk
      rw [fadingInnovDiag_apply_of_ne ρ hlk, mul_zero]
    · simp
  simp_rw [hterm]
  set m := min (i : ℕ) (j : ℕ)
  have hm_lt : m < n := lt_of_le_of_lt (Nat.min_le_left _ _) i.isLt
  let g : ℕ → ℝ := fun k ↦
    if k ≤ m then fadingInnovDiagEntry ρ k * ρ ^ (((i : ℕ) - k) + ((j : ℕ) - k)) else 0
  symm
  change (∑ k : Fin n, g (k : ℕ)) = _
  rw [Fin.sum_univ_eq_sum_range g]
  have hsub : Finset.range (m + 1) ⊆ Finset.range n :=
    Finset.range_mono (Nat.succ_le_of_lt hm_lt)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_range_succ']
    have h0 : g 0 = ρ ^ ((i : ℕ) + (j : ℕ)) := by
      simp [g, fadingInnovDiagEntry]
    have hsucc : ∑ k ∈ Finset.range m, g (k + 1) =
        ∑ k ∈ Finset.range m,
          (1 - ρ ^ 2) * ρ ^ (((i : ℕ) - (k + 1)) + ((j : ℕ) - (k + 1))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
      simp [g, hkm, fadingInnovDiagEntry]
    rw [h0, hsucc, add_comm, telescoping_fading_sum]
    congr 1
    rcases le_total (i : ℕ) (j : ℕ) with hij | hij
    · have hm_eq : m = (i : ℕ) := Nat.min_eq_left hij
      omega
    · have hm_eq : m = (j : ℕ) := Nat.min_eq_right hij
      omega
  · intro k _ hnot
    have hkm : ¬ (k ≤ m) := fun h ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [g, hkm]

/-- Diagonalization identity $L_n \Sigma_{H^n} L_n^\top = \Delta_n$. -/
theorem fadingUnitLower_mul_fadingCovMatrix_mul_transpose (n : ℕ) (ρ : ℝ) :
    fadingUnitLower n ρ * fadingCovMatrix n ρ * (fadingUnitLower n ρ)ᵀ =
      fadingInnovDiag n ρ := by
  rw [fadingCovMatrix_eq_cholesky]
  have h1 : fadingUnitLower n ρ *
      (fadingUnitLowerInv n ρ * fadingInnovDiag n ρ * (fadingUnitLowerInv n ρ)ᵀ) *
      (fadingUnitLower n ρ)ᵀ =
      (fadingUnitLower n ρ * fadingUnitLowerInv n ρ) * fadingInnovDiag n ρ *
      (fadingUnitLower n ρ * fadingUnitLowerInv n ρ)ᵀ := by
    simp only [Matrix.mul_assoc, Matrix.transpose_mul]
  rw [h1, fadingUnitLower_mul_fadingUnitLowerInv, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one]

/-- **Exact determinant of the Kac–Murdock–Szegő covariance matrix**:
for $n \ge 1$, $\det \Sigma_{H^n} = (1 - \rho^2)^{n - 1}$. -/
theorem det_fadingCovMatrix {n : ℕ} (hn : 0 < n) (ρ : ℝ) :
    (fadingCovMatrix n ρ).det = (1 - ρ ^ 2) ^ (n - 1) := by
  rw [fadingCovMatrix_eq_cholesky, Matrix.det_mul, Matrix.det_mul, det_fadingUnitLowerInv,
    Matrix.det_transpose, det_fadingUnitLowerInv, one_mul, mul_one, fadingInnovDiag,
    Matrix.det_diagonal]
  rcases n with _ | m
  · omega
  · rw [Fin.prod_univ_succ]
    simp [fadingInnovDiagEntry]

/-- For $\rho \in [0, 1]$, the Kac–Murdock–Szegő fading covariance matrix $\Sigma_{H^n}$ is
positive semidefinite. -/
theorem posSemidef_fadingCovMatrix (n : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    (fadingCovMatrix n ρ).PosSemidef := by
  have hdiag : (fadingInnovDiag n ρ).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    dsimp [fadingInnovDiagEntry]
    split_ifs
    · exact zero_le_one
    · nlinarith
  rw [fadingCovMatrix_eq_cholesky]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same (fadingUnitLowerInv n ρ)

/-- For $\rho \in [0, 1)$, the innovation variance matrix $\Delta_n$ is positive definite. -/
theorem posDef_fadingInnovDiag (n : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (fadingInnovDiag n ρ).PosDef := by
  rw [fadingInnovDiag, Matrix.posDef_diagonal_iff]
  intro i
  dsimp [fadingInnovDiagEntry]
  split_ifs
  · exact zero_lt_one
  · nlinarith

/-- For $\rho \in [0, 1)$, the Kac–Murdock–Szegő fading covariance matrix $\Sigma_{H^n}$ is
positive definite. -/
theorem posDef_fadingCovMatrix (n : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (fadingCovMatrix n ρ).PosDef := by
  have hpsd := posSemidef_fadingCovMatrix n hρ₀ hρ₁.le
  refine hpsd.posDef_iff_det_ne_zero.mpr ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [det_fadingCovMatrix hn]
    have hpos : 0 < 1 - ρ ^ 2 := by nlinarith
    exact pow_ne_zero _ hpos.ne'

/-- The inverse $\Delta_n^{-1} = \mathrm{diag}(1, (1 - \rho^2)^{-1}, \dots, (1 - \rho^2)^{-1})$
of the innovation variance matrix $\Delta_n$. -/
def fadingInnovDiagInv (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) = 0 then 1 else (1 - ρ ^ 2)⁻¹

/-- For $\rho \in [0, 1)$, `fadingInnovDiag n ρ * fadingInnovDiagInv n ρ = 1`. -/
theorem fadingInnovDiag_mul_fadingInnovDiagInv (n : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    fadingInnovDiag n ρ * fadingInnovDiagInv n ρ = 1 := by
  have hne : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  rw [fadingInnovDiag, fadingInnovDiagInv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  dsimp [fadingInnovDiagEntry]
  split_ifs
  · ring
  · exact mul_inv_cancel₀ hne

/-- The tridiagonal precision matrix $\Sigma_{H^n}^{-1} = L_n^\top \Delta_n^{-1} L_n$. -/
def fadingPrecisionMatrix (n : ℕ) (ρ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (fadingUnitLower n ρ)ᵀ * fadingInnovDiagInv n ρ * fadingUnitLower n ρ

/-- Right inverse identity $\Sigma_{H^n} \Sigma_{H^n}^{-1} = I_n$ for $\rho \in [0, 1)$. -/
theorem fadingCovMatrix_mul_fadingPrecisionMatrix (n : ℕ) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    fadingCovMatrix n ρ * fadingPrecisionMatrix n ρ = 1 := by
  rw [fadingCovMatrix_eq_cholesky, fadingPrecisionMatrix]
  have h1 :
      (fadingUnitLowerInv n ρ * fadingInnovDiag n ρ * (fadingUnitLowerInv n ρ)ᵀ) *
        ((fadingUnitLower n ρ)ᵀ * fadingInnovDiagInv n ρ * fadingUnitLower n ρ) =
      fadingUnitLowerInv n ρ * fadingInnovDiag n ρ *
        ((fadingUnitLower n ρ * fadingUnitLowerInv n ρ)ᵀ * fadingInnovDiagInv n ρ) *
        fadingUnitLower n ρ := by
    simp only [Matrix.mul_assoc, Matrix.transpose_mul]
  rw [h1, fadingUnitLower_mul_fadingUnitLowerInv, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_assoc (fadingUnitLowerInv n ρ),
    fadingInnovDiag_mul_fadingInnovDiagInv n hρ₀ hρ₁, Matrix.mul_one,
    fadingUnitLowerInv_mul_fadingUnitLower]

/-- Explicit inverse formula $(\Sigma_{H^n})^{-1} = L_n^\top \Delta_n^{-1} L_n$ for
$\rho \in [0, 1)$. -/
theorem inv_fadingCovMatrix (n : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (fadingCovMatrix n ρ)⁻¹ = fadingPrecisionMatrix n ρ :=
  Matrix.inv_eq_right_inv (fadingCovMatrix_mul_fadingPrecisionMatrix n hρ₀ hρ₁)

/-- Diagonal entries of `fadingPrecisionMatrix n ρ`. -/
theorem fadingPrecisionMatrix_apply_self {n : ℕ} (ρ : ℝ) (i : Fin n) :
    fadingPrecisionMatrix n ρ i i =
      (if (i : ℕ) = 0 then (1 : ℝ) else (1 - ρ ^ 2)⁻¹) +
        if (i : ℕ) + 1 < n then ρ ^ 2 * (1 - ρ ^ 2)⁻¹ else 0 := by
  rw [fadingPrecisionMatrix, Matrix.mul_apply]
  have hterm : ∀ k : Fin n,
      ((fadingUnitLower n ρ)ᵀ * fadingInnovDiagInv n ρ) i k * fadingUnitLower n ρ k i =
        (if (k : ℕ) = 0 then (1 : ℝ) else (1 - ρ ^ 2)⁻¹) * (fadingUnitLower n ρ k i) ^ 2 := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp only [Matrix.transpose_apply, fadingInnovDiagInv, Matrix.diagonal_apply_eq]
      ring
    · intro l _ hlk
      simp [fadingInnovDiagInv, Matrix.diagonal_apply_ne _ hlk]
    · simp
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hii : fadingUnitLower n ρ i i = 1 := by simp
  rw [hii, one_pow, mul_one]
  congr 1
  by_cases h : (i : ℕ) + 1 < n
  · rw [ite_eq_left h]
    let iSucc : Fin n := ⟨(i : ℕ) + 1, h⟩
    have hiSucc_ne : iSucc ≠ i := by
      intro heq
      have := congrArg Fin.val heq
      dsimp [iSucc] at this
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hiSucc_ne, Finset.mem_univ iSucc⟩)]
    have hzero : ∑ k ∈ (Finset.univ.erase i).erase iSucc,
        (if (k : ℕ) = 0 then (1 : ℝ) else (1 - ρ ^ 2)⁻¹) * (fadingUnitLower n ρ k i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk1 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      have hk2 : k ≠ iSucc := (Finset.mem_erase.mp hk).1
      have hval : (k : ℕ) ≠ (i : ℕ) + 1 := fun hv ↦ hk2 (Fin.ext hv)
      simp [fadingUnitLower_apply, hk1, hval]
    rw [hzero, add_zero]
    have hiSucc_val : fadingUnitLower n ρ iSucc i = -ρ := by
      simp [fadingUnitLower_apply, hiSucc_ne, iSucc]
    rw [hiSucc_val]
    have hne0 : (iSucc : ℕ) ≠ 0 := by dsimp [iSucc]; omega
    rw [ite_eq_right hne0]
    ring
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : k ≠ i := (Finset.mem_erase.mp hk).1
    have hval : (k : ℕ) ≠ (i : ℕ) + 1 := by have := k.isLt; omega
    simp [fadingUnitLower_apply, hk1, hval]

/-- **Explicit closed-form trace of the Kac–Murdock–Szegő precision matrix**:
for $n \ge 1$ and $\rho \in [0, 1)$,
$\mathrm{tr}(\Sigma_{H^n}^{-1}) = \frac{n + (n - 2)\rho^2}{1 - \rho^2}$. -/
theorem trace_inv_fadingCovMatrix {n : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ((fadingCovMatrix n ρ)⁻¹).trace = ((n : ℝ) + ((n : ℝ) - 2) * ρ ^ 2) / (1 - ρ ^ 2) := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  rw [inv_fadingCovMatrix n hρ₀ hρ₁, Matrix.trace]
  simp only [Matrix.diag_apply, fadingPrecisionMatrix_apply_self]
  rw [Finset.sum_add_distrib]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsum1 : ∑ i : Fin (m + 1), (if (i : ℕ) = 0 then (1 : ℝ) else (1 - ρ ^ 2)⁻¹) =
      1 + (m : ℝ) * (1 - ρ ^ 2)⁻¹ := by
    rw [Fin.sum_univ_succ]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ i : Fin (m + 1), (if (i : ℕ) + 1 < m + 1 then ρ ^ 2 * (1 - ρ ^ 2)⁻¹ else 0) =
      (m : ℝ) * (ρ ^ 2 * (1 - ρ ^ 2)⁻¹) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
    have hlt : ∀ i : Fin m, (i : ℕ) + 1 < m + 1 := fun i ↦ Nat.add_lt_add_right i.isLt 1
    simp [hlt, Finset.sum_const, nsmul_eq_mul]
  rw [hsum1, hsum2, Nat.cast_add, Nat.cast_one]
  field_simp [h1ρ]
  ring

/-- The jointly Gaussian fading distribution $P_{H^n} = \mathcal{N}(0, \Sigma_{H^n})$ on
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). -/
def fadingMeasure (n : ℕ) (ρ : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (fadingCovMatrix n ρ)

/-- Definitional unfolding of `fadingMeasure`. -/
theorem fadingMeasure_def (n : ℕ) (ρ : ℝ) :
    fadingMeasure n ρ = multivariateGaussian 0 (fadingCovMatrix n ρ) :=
  rfl

/-- `fadingMeasure n ρ` is a probability measure on `EuclideanSpace ℝ (Fin n)`. -/
instance isProbabilityMeasure_fadingMeasure (n : ℕ) (ρ : ℝ) :
    IsProbabilityMeasure (fadingMeasure n ρ) := by
  rw [fadingMeasure_def]
  infer_instance

/-- The Lebesgue density $f_{H^n}(h^n)$ of $P_{H^n} = \mathcal{N}(0, \Sigma_{H^n})$. -/
def fadingDensity (n : ℕ) (ρ : ℝ) (h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  multivariateGaussianPDFReal 0 (fadingCovMatrix n ρ) h

/-- Definitional unfolding of `fadingDensity`. -/
theorem fadingDensity_def (n : ℕ) (ρ : ℝ) (h : EuclideanSpace ℝ (Fin n)) :
    fadingDensity n ρ h = multivariateGaussianPDFReal 0 (fadingCovMatrix n ρ) h :=
  rfl

/-- For $\rho \in [0, 1)$, $P_{H^n}$ is Lebesgue measure weighted by `fadingDensity n ρ`. -/
theorem fadingMeasure_eq_withDensity (n : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    fadingMeasure n ρ =
      volume.withDensity (fun h ↦ ENNReal.ofReal (fadingDensity n ρ h)) := by
  rw [fadingMeasure_def,
    multivariateGaussian_eq_withDensity (posDef_fadingCovMatrix n hρ₀ hρ₁) 0,
    multivariateGaussianPDF_def]
  rfl

end FadingCovariance

end Papers.arxiv_2604_16062
