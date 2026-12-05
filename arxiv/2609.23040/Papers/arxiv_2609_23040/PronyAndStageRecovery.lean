module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuanzhou Chen, Ashwin Pananjady, "Signal
   recovery in the polychromatic computed tomography model: Injectivity and complexity",
   arXiv:2609.23040 (v1), https://arxiv.org/abs/2609.23040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2609_23040.Model

/-!
# Constructive Measurement Ensemble, Prony Stage 1, Vandermonde Stage 2, and Lemma 1

This module formalizes the constructive measurement ensemble `\eqref{eq:measurement-ensemble}`
(Section 2.1) and the two-stage signal recovery proof of Lemma 1 (`\label{lem_1}`, Section 3.1)
from Xuanzhou Chen and Ashwin Pananjady, *"Signal recovery in the polychromatic computed
tomography model: Injectivity and complexity"* (`arXiv:2609.23040v1`):

1. **Constructive measurement ensemble**:
   Given `d` vectors `r : Fin d → EuclideanSpace ℝ (Fin d)` (the columns of `R`), the ensemble
   consists of:
   - Stage 1: `a_k = k r_1` for `k = 1, …, 2W - 1` (`2W - 1` vectors);
   - Stage 2: `a_{\ell W + k} = r_\ell + k r_1` for `\ell = 2, …, d` and
     `k = 0, …, W - 1` (`(d - 1) W` vectors);
   totalling `n = (2W - 1) + (d - 1) W = W d + W - 1` measurements (`measurementCount_eq`).
2. **Exponential inner-product shorthand $P_{j,\ell} = \exp(-\langle r_\ell, x^*_j \rangle)$**:
   Strict positivity, logarithmic inversion $-\log P_{j,\ell} = \langle r_\ell, x^*_j \rangle$, and
   equivalence between distinctness of $\langle r_1, x^*_j \rangle$ and distinctness of $P_{j,1}$.
3. **Stage 1 recovery via Prony's method**:
   - The first `2W - 1` measurements together with the known sum $\sum_{j=1}^W s_j$ yield the
     `2W` consecutive power moments $m_k = \sum_{j=1}^W s_j P_{j,1}^k$ for `k = 0, …, 2W - 1`.
   - The $W \times W$ Prony Hankel matrix $H_{k,r} = m_{k+r}$ factors as
     $H = U \mathrm{diag}(s) U^T$ where $U = (\mathrm{Vandermonde}(P_{\cdot,1}))^T$,
     so $\det(H) = \det(U)^2 \prod_{j=1}^W s_j \neq 0$.
   - **Prony Moment Uniqueness (`prony_moment_uniqueness`)**: When $P_{1,1}, \dots, P_{W,1}$ are
     distinct and $s_j \neq 0$, the `2W` moments $m_0, \dots, m_{2W-1}$ uniquely determine
     $\{(P_{j,1}, s_j)\}_{j=1}^W$ up to a unique permutation $\sigma \in S_W$.
4. **Stage 2 recovery via Vandermonde-diagonal linear system**:
   For each $\ell \in \{2, \dots, d\}$, the measurements at $r_\ell + k r_1$ ($k = 0, \dots, W-1$)
   form the linear system $V P_{\cdot,\ell} = y^{(\ell)}$ with
   $V = U \cdot \mathrm{diag}(s_1, \dots, s_W)$ and determinant
   $$\det(V) = \det(U) \cdot \left(\prod_{j=1}^W s_j\right)
     = \left(\prod_{1 \le a < b \le W} (P_{b,1} - P_{a,1})\right)
       \cdot \left(\prod_{j=1}^W s_j\right) \neq 0.$$
5. **Lemma 1**:
   If $\langle r_1, x^*_1 \rangle, \dots, \langle r_1, x^*_W \rangle$ are distinct, then the
   measurement ensemble `\eqref{eq:measurement-ensemble}` uniquely recovers the inner products
   $\langle r_\ell, x^*_j \rangle$ for all $\ell \in [d]$ and $j \in [W]$ (up to a single global
   weight-preserving wavelength permutation $\sigma \in S_W$ with $s \circ \sigma = s$, and
   strictly without permutation whenever $s$ is injective or the Stage-1 projections are ordered).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_23040

open scoped RealInnerProductSpace BigOperators Matrix
open Polynomial

/-! ### Section 2.1: Constructive Measurement Ensemble -/

/-- Total number of measurements in the two-stage ensemble `\eqref{eq:measurement-ensemble}`:
`n = (2W - 1) + (d - 1) * W`. -/
def measurementCount (W d : ℕ) : ℕ :=
  (2 * W - 1) + (d - 1) * W

/-- Algebraic identity for the ensemble sample size (Section 2.1, p. 3):
`(2W - 1) + (d - 1) * W = W * d + W - 1` whenever `W ≥ 1` and `d ≥ 1`. -/
theorem measurementCount_eq {W d : ℕ} (hW : 1 ≤ W) (hd : 1 ≤ d) :
    measurementCount W d = W * d + W - 1 := by
  unfold measurementCount
  rcases Nat.exists_eq_add_of_le hW with ⟨w, rfl⟩
  rcases Nat.exists_eq_add_of_le hd with ⟨m, rfl⟩
  simp only [Nat.add_sub_cancel_left]
  ring_nf
  omega

/-- When `W = 1`, the ensemble size `measurementCount 1 d` equals `d` (tight monochromatic
threshold noted after Theorem 1, p. 3). -/
@[simp]
theorem measurementCount_one (d : ℕ) (hd : 1 ≤ d) :
    measurementCount 1 d = d := by
  unfold measurementCount
  omega

/-- Stage-1 measurement vectors $a_k = (k + 1) r_1$ for $k \in \{0, \dots, 2W - 2\}$,
corresponding to $k r_1$ for $k = 1, \dots, 2W - 1$ in Equation `\eqref{eq:stage1}`. -/
def stage1Vector {W d : ℕ} [NeZero d] (r : Fin d → EuclideanSpace ℝ (Fin d))
    (k : Fin (2 * W - 1)) : EuclideanSpace ℝ (Fin d) :=
  ((k.1 + 1 : ℕ) : ℝ) • r 0

/-- Stage-2 measurement vectors $r_\ell + k r_1$ for column index $\ell \in \mathrm{Fin}\, d$ and
$k \in \{0, \dots, W - 1\}$ in Equation `\eqref{eq:stage2}`. -/
def stage2Vector {W d : ℕ} [NeZero d] (r : Fin d → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin d) (k : Fin W) : EuclideanSpace ℝ (Fin d) :=
  r ℓ + (k.1 : ℝ) • r 0

/-- Combined measurement ensemble of size `measurementCount W d = (2W - 1) + (d - 1)W` from
Equations `\eqref{eq:stage1}`–`\eqref{eq:stage2}`:
- indices `i < 2W - 1` are the Stage-1 vectors `(i + 1) • r 0`;
- indices `i = (2W - 1) + m` with `m = (ℓ - 1) * W + k` (`1 ≤ ℓ < d`, `0 ≤ k < W`) are the
  Stage-2 vectors `r ℓ + k • r 0`. -/
def measurementEnsemble (W : ℕ) {d : ℕ} [NeZero d]
    (r : Fin d → EuclideanSpace ℝ (Fin d))
    (i : Fin (measurementCount W d)) : EuclideanSpace ℝ (Fin d) :=
  if h : i.1 < 2 * W - 1 then
    stage1Vector (W := W) r ⟨i.1, h⟩
  else
    have hW : 0 < W := by
      by_contra hW0
      have h0 : W = 0 := by omega
      have hi := i.2
      simp [measurementCount, h0] at hi
    have hm : i.1 - (2 * W - 1) < W * (d - 1) := by
      have hi := i.2
      unfold measurementCount at hi
      rw [mul_comm W (d - 1)]
      omega
    have hdiv : (i.1 - (2 * W - 1)) / W + 1 < d :=
      Nat.add_lt_of_lt_sub (Nat.div_lt_of_lt_mul hm)
    stage2Vector (W := W) r
      ⟨(i.1 - (2 * W - 1)) / W + 1, hdiv⟩
      ⟨(i.1 - (2 * W - 1)) % W, Nat.mod_lt (i.1 - (2 * W - 1)) hW⟩

/-- Embedding of Stage-1 index `k : Fin (2 * W - 1)` into `Fin (measurementCount W d)`. -/
def stage1Index (d : ℕ) {W : ℕ} (k : Fin (2 * W - 1)) : Fin (measurementCount W d) :=
  ⟨k.1, by unfold measurementCount; omega⟩

/-- Evaluating `measurementEnsemble` at `stage1Index d k` gives `stage1Vector r k`. -/
@[simp]
theorem measurementEnsemble_stage1Index {W d : ℕ} [NeZero d]
    (r : Fin d → EuclideanSpace ℝ (Fin d)) (k : Fin (2 * W - 1)) :
    measurementEnsemble W r (stage1Index d k) = stage1Vector r k := by
  dsimp only [measurementEnsemble, stage1Index]
  rw [dite_eq_left k.2]

/-- Embedding of Stage-2 pair `(ℓ, k)` (for `ℓ : Fin d` with `0 < ℓ.1` and `k : Fin W`) into
`Fin (measurementCount W d)`. -/
def stage2Index {W d : ℕ} (ℓ : Fin d) (hℓ : 0 < ℓ.1) (k : Fin W) :
    Fin (measurementCount W d) :=
  ⟨(2 * W - 1) + ((ℓ.1 - 1) * W + k.1), by
    unfold measurementCount
    have h1 : ℓ.1 - 1 + 1 ≤ d - 1 := by omega
    have h2 : (ℓ.1 - 1) * W + k.1 < (ℓ.1 - 1 + 1) * W := by
      rw [Nat.add_one_mul]
      linarith [k.2]
    have h3 : (ℓ.1 - 1 + 1) * W ≤ (d - 1) * W := Nat.mul_le_mul_right W h1
    omega⟩

/-- Evaluating `measurementEnsemble` at `stage2Index ℓ hℓ k` gives `stage2Vector r ℓ k`. -/
@[simp]
theorem measurementEnsemble_stage2Index {W d : ℕ} [NeZero d]
    (r : Fin d → EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) (hℓ : 0 < ℓ.1) (k : Fin W) :
    measurementEnsemble W r (stage2Index ℓ hℓ k) = stage2Vector r ℓ k := by
  have hW : 0 < W := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 k)
  have hnot : ¬ ((stage2Index ℓ hℓ k).1 < 2 * W - 1) := by
    simp [stage2Index]
  dsimp only [measurementEnsemble]
  rw [dite_eq_right hnot]
  have hm : (stage2Index ℓ hℓ k).1 - (2 * W - 1) = (ℓ.1 - 1) * W + k.1 := by
    simp [stage2Index]
  have hdiv : ((ℓ.1 - 1) * W + k.1) / W + 1 = ℓ.1 := by
    rw [mul_comm (ℓ.1 - 1) W, Nat.mul_add_div hW, Nat.div_eq_of_lt k.2, add_zero]
    omega
  have hmod : ((ℓ.1 - 1) * W + k.1) % W = k.1 := by
    rw [mul_comm (ℓ.1 - 1) W, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
  congr 1
  · ext; simp [hm, hdiv]
  · ext; simp [hm, hmod]

/-! ### Section 2.2: Exponential Inner-Product Shorthand $P_{j,\ell}$ -/

/-- Shorthand $P_{j,\ell} = \exp(-\langle r_\ell, x_j \rangle)$ from the proof of Lemma 1
(Section 3.1, p. 4). -/
def expNegInner {W d : ℕ} (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x : Fin W → EuclideanSpace ℝ (Fin d)) (j : Fin W) (ℓ : Fin d) : ℝ :=
  Real.exp (- ⟪r ℓ, x j⟫)

/-- Every entry $P_{j,\ell} = \exp(-\langle r_\ell, x_j \rangle)$ is strictly positive. -/
theorem expNegInner_pos {W d : ℕ} (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x : Fin W → EuclideanSpace ℝ (Fin d)) (j : Fin W) (ℓ : Fin d) :
    0 < expNegInner r x j ℓ :=
  Real.exp_pos _

/-- Every entry $P_{j,\ell}$ is nonzero. -/
theorem expNegInner_ne_zero {W d : ℕ} (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x : Fin W → EuclideanSpace ℝ (Fin d)) (j : Fin W) (ℓ : Fin d) :
    expNegInner r x j ℓ ≠ 0 :=
  Real.exp_ne_zero _

/-- Logarithmic inversion $-\log P_{j,\ell} = \langle r_\ell, x_j \rangle$. -/
@[simp]
theorem neg_log_expNegInner {W d : ℕ} (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x : Fin W → EuclideanSpace ℝ (Fin d)) (j : Fin W) (ℓ : Fin d) :
    - Real.log (expNegInner r x j ℓ) = ⟪r ℓ, x j⟫ := by
  simp [expNegInner]

/-- Injectivity of the exponential map $\langle r_\ell, x_j \rangle \mapsto P_{j,\ell}$
(Section 3.1, p. 4: "recovering $P_{j,\ell}$ is equivalent to recovering
$\langle r_\ell, x^*_j \rangle$"). -/
theorem expNegInner_eq_iff {W d : ℕ} (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x x' : Fin W → EuclideanSpace ℝ (Fin d)) (j j' : Fin W) (ℓ ℓ' : Fin d) :
    expNegInner r x j ℓ = expNegInner r x' j' ℓ' ↔ ⟪r ℓ, x j⟫ = ⟪r ℓ', x' j'⟫ := by
  simp [expNegInner]

/-- Distinctness of the first-column inner products $\langle r_1, x_1 \rangle, \dots,
\langle r_1, x_W \rangle$ is equivalent to distinctness of $P_{1,1}, \dots, P_{W,1}$. -/
theorem expNegInner_first_injective_iff {W d : ℕ} [NeZero d]
    (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x : Fin W → EuclideanSpace ℝ (Fin d)) :
    Function.Injective (fun j : Fin W ↦ expNegInner r x j 0) ↔
      Function.Injective (fun j : Fin W ↦ ⟪r 0, x j⟫) := by
  constructor
  · intro hinj i j hij
    apply hinj
    dsimp
    rw [expNegInner_eq_iff]
    exact hij
  · intro hinj i j hij
    apply hinj
    dsimp at hij ⊢
    rwa [← expNegInner_eq_iff r x x i j 0 0]

/-! ### Section 2.3: Stage 1 Moments and Prony's Method -/

/-- Power moments $m_k = \sum_{j=1}^W s_j P_j^k$ of the discrete measure
$\sum_{j=1}^W s_j \delta_{P_j}$ in Stage 1 of the proof of Lemma 1 (Section 3.1, p. 4). -/
def pronyMoment {W : ℕ} (s P : Fin W → ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin W, s j * (P j) ^ k

/-- At $k = 0$, the 0-th Prony moment is the known sum of spectral weights $\sum_{j=1}^W s_j$. -/
@[simp]
theorem pronyMoment_zero {W : ℕ} (s P : Fin W → ℝ) :
    pronyMoment s P 0 = ∑ j : Fin W, s j := by
  simp [pronyMoment]

/-- Polychromatic observation along any scalar multiple `(k : ℝ) • r 0` equals the `k`-th Prony
moment of $P_{j,1} = \exp(-\langle r_1, x_j \rangle)$. -/
theorem polychromaticObs_nat_smul_first {W d : ℕ} [NeZero d] (s : Fin W → ℝ)
    (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x : Fin W → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    polychromaticObs s x ((k : ℝ) • r 0) =
      pronyMoment s (fun j ↦ expNegInner r x j 0) k := by
  rw [polychromaticObs_def]
  unfold pronyMoment expNegInner
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, ← Real.exp_nat_mul]
  ring_nf

/-- Stage-1 observation at `stage1Vector r k` equals the `(k + 1)`-th Prony moment
$\sum_{j=1}^W s_j P_{j,1}^{k+1}$ (Section 3.1, Stage 1, p. 4). -/
theorem polychromaticObs_stage1Vector {W d : ℕ} [NeZero d] (s : Fin W → ℝ)
    (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x : Fin W → EuclideanSpace ℝ (Fin d)) (k : Fin (2 * W - 1)) :
    polychromaticObs s x (stage1Vector r k) =
      pronyMoment s (fun j ↦ expNegInner r x j 0) (k.1 + 1) := by
  unfold stage1Vector
  exact polychromaticObs_nat_smul_first s r x (k.1 + 1)

/-- If two signal tuples `x` and `x'` agree on the Stage-1 measurements of `measurementEnsemble`,
then their first-column exponential projections have identical Prony moments $m_k$ for all
$k \in \{0, \dots, 2W - 1\}$. -/
theorem pronyMoment_eq_of_stage1_eq {W d : ℕ} [NeZero d] (s : Fin W → ℝ)
    (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x x' : Fin W → EuclideanSpace ℝ (Fin d))
    (h1 : ∀ k : Fin (2 * W - 1),
      polychromaticForward s (measurementEnsemble W r) x' (stage1Index d k) =
        polychromaticForward s (measurementEnsemble W r) x (stage1Index d k)) :
    ∀ k < 2 * W,
      pronyMoment s (fun j ↦ expNegInner r x' j 0) k =
        pronyMoment s (fun j ↦ expNegInner r x j 0) k := by
  intro k hk
  rcases k with _ | k
  · simp
  · have hk' : k < 2 * W - 1 := by omega
    have hobs := h1 ⟨k, hk'⟩
    simpa [polychromaticForward_eq_polychromaticObs, measurementEnsemble_stage1Index,
      polychromaticObs_stage1Vector] using hobs

/-- Prony locator polynomial $\Lambda(X) = \prod_{j=1}^W (X - P_j)$ whose roots are the support
points $\{P_1, \dots, P_W\}$. -/
def pronyLocatorPoly {W : ℕ} (P : Fin W → ℝ) : ℝ[X] :=
  ∏ j : Fin W, (X - C (P j))

/-- The Prony $W \times W$ Hankel moment matrix $H_{k,r} = m_{k+r} = \sum_{j=1}^W s_j P_j^{k+r}$. -/
def pronyHankelMatrix {W : ℕ} (s P : Fin W → ℝ) : Matrix (Fin W) (Fin W) ℝ :=
  Matrix.of fun k r : Fin W ↦ pronyMoment s P (k.1 + r.1)

/-- Vandermonde congruence factorization of the Prony Hankel matrix:
$H = U \cdot \mathrm{diag}(s_1, \dots, s_W) \cdot U^T$ where
$U = (\mathrm{vandermonde}\, P)^T$. -/
theorem pronyHankelMatrix_eq_vandermonde_transpose_mul_diagonal_mul_vandermonde
    {W : ℕ} (s P : Fin W → ℝ) :
    pronyHankelMatrix s P =
      (Matrix.vandermonde P)ᵀ * Matrix.diagonal s * Matrix.vandermonde P := by
  ext k r
  simp only [pronyHankelMatrix, pronyMoment, Matrix.of_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.vandermonde_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]
  ring

/-- Determinant of the Prony Hankel matrix:
$\det(H) = \det(\mathrm{vandermonde}\, P)^2 \cdot \prod_{j=1}^W s_j$. -/
theorem det_pronyHankelMatrix {W : ℕ} (s P : Fin W → ℝ) :
    (pronyHankelMatrix s P).det =
      (Matrix.vandermonde P).det ^ 2 * ∏ j : Fin W, s j := by
  rw [pronyHankelMatrix_eq_vandermonde_transpose_mul_diagonal_mul_vandermonde,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  ring

/-- The Prony Hankel matrix is nonsingular ($\det(H) \neq 0$) whenever $P_1, \dots, P_W$ are
distinct and $s_1, \dots, s_W > 0$. -/
theorem det_pronyHankelMatrix_ne_zero {W : ℕ} {s P : Fin W → ℝ}
    (hs : IsPositiveSpectrum s) (hP : Function.Injective P) :
    (pronyHankelMatrix s P).det ≠ 0 := by
  rw [det_pronyHankelMatrix]
  refine mul_ne_zero (pow_ne_zero 2 (Matrix.det_vandermonde_ne_zero_iff.mpr hP)) ?_
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hs j).ne'

/-- The Prony locator polynomial $\Lambda(X) = \prod_{j=1}^W (X - P_j)$ is monic. -/
theorem pronyLocatorPoly_monic {W : ℕ} (P : Fin W → ℝ) :
    (pronyLocatorPoly P).Monic :=
  Polynomial.monic_prod_of_monic Finset.univ (fun j ↦ X - C (P j))
    (fun j _ ↦ Polynomial.monic_X_sub_C (P j))

/-- The Prony locator polynomial $\Lambda(X) = \prod_{j=1}^W (X - P_j)$ has degree $W$. -/
@[simp]
theorem natDegree_pronyLocatorPoly {W : ℕ} (P : Fin W → ℝ) :
    (pronyLocatorPoly P).natDegree = W := by
  unfold pronyLocatorPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C (P j))]
  simp

/-- Every support point $P_j$ is a root of the Prony locator polynomial $\Lambda(X)$. -/
@[simp]
theorem pronyLocatorPoly_eval_eq_zero {W : ℕ} (P : Fin W → ℝ) (j : Fin W) :
    (pronyLocatorPoly P).eval (P j) = 0 := by
  unfold pronyLocatorPoly
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- **Prony Hankel Linear System**: the lower-degree coefficients
$c_r = [X^r]\,\Lambda(X)$ ($0 \le r < W$) of the Prony locator polynomial satisfy
$H c = -(m_W, m_{W+1}, \dots, m_{2W-1})^\top$. -/
theorem pronyHankelMatrix_mulVec_locatorCoeff {W : ℕ} (s P : Fin W → ℝ) :
    pronyHankelMatrix s P *ᵥ (fun r : Fin W ↦ (pronyLocatorPoly P).coeff r.1) =
      fun k : Fin W ↦ - pronyMoment s P (k.1 + W) := by
  have hlead : (pronyLocatorPoly P).coeff W = 1 := by
    simpa [natDegree_pronyLocatorPoly P] using (pronyLocatorPoly_monic P).coeff_natDegree
  ext k
  apply eq_neg_of_add_eq_zero_left
  have hzero : ∑ j : Fin W, s j * (P j) ^ k.1 * (pronyLocatorPoly P).eval (P j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [pronyLocatorPoly_eval_eq_zero P j, mul_zero]
  have heval : ∀ x : ℝ,
      (pronyLocatorPoly P).eval x =
        (∑ r : Fin W, (pronyLocatorPoly P).coeff r.1 * x ^ r.1) + x ^ W := by
    intro x
    rw [Polynomial.eval_eq_sum_range, natDegree_pronyLocatorPoly P, Finset.sum_range_succ,
      hlead, one_mul, Fin.sum_univ_eq_sum_range (fun r ↦ (pronyLocatorPoly P).coeff r * x ^ r) W]
  have hexpand :
      ∑ j : Fin W, s j * (P j) ^ k.1 * (pronyLocatorPoly P).eval (P j) =
        (pronyHankelMatrix s P *ᵥ (fun r : Fin W ↦ (pronyLocatorPoly P).coeff r.1)) k +
          pronyMoment s P (k.1 + W) := by
    simp_rw [heval, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct, pronyHankelMatrix, Matrix.of_apply, pronyMoment,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]
      ring
    · unfold pronyMoment
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]
      ring
  linarith [hzero, hexpand]

/-- **Uniqueness of the Prony Locator Polynomial from the Hankel System**:
when $s_1, \dots, s_W > 0$ and $P_1, \dots, P_W$ are distinct, $\Lambda(X)$ is the unique monic
polynomial of degree $W$ whose coefficients solve the Prony Hankel linear system
$H c = -(m_{k+W})_{k=0}^{W-1}$. -/
theorem pronyLocatorPoly_eq_of_hankel_eq {W : ℕ} {s P : Fin W → ℝ}
    (hs : IsPositiveSpectrum s) (hP : Function.Injective P) {q : ℝ[X]}
    (hq_monic : q.Monic) (hq_deg : q.natDegree = W)
    (hq_sys : pronyHankelMatrix s P *ᵥ (fun r : Fin W ↦ q.coeff r.1) =
      fun k : Fin W ↦ - pronyMoment s P (k.1 + W)) :
    q = pronyLocatorPoly P := by
  have hunit : IsUnit (pronyHankelMatrix s P).det :=
    isUnit_iff_ne_zero.mpr (det_pronyHankelMatrix_ne_zero hs hP)
  have hmul_eq :
      pronyHankelMatrix s P *ᵥ (fun r : Fin W ↦ q.coeff r.1) =
        pronyHankelMatrix s P *ᵥ (fun r : Fin W ↦ (pronyLocatorPoly P).coeff r.1) := by
    rw [hq_sys, pronyHankelMatrix_mulVec_locatorCoeff]
  have hcoeff_vec :
      (fun r : Fin W ↦ q.coeff r.1) = fun r : Fin W ↦ (pronyLocatorPoly P).coeff r.1 := by
    calc (fun r : Fin W ↦ q.coeff r.1)
        = (1 : Matrix (Fin W) (Fin W) ℝ) *ᵥ (fun r : Fin W ↦ q.coeff r.1) :=
          (Matrix.one_mulVec _).symm
      _ = ((pronyHankelMatrix s P)⁻¹ * pronyHankelMatrix s P) *ᵥ
            (fun r : Fin W ↦ q.coeff r.1) := by
          rw [Matrix.nonsing_inv_mul _ hunit]
      _ = (pronyHankelMatrix s P)⁻¹ *ᵥ
            (pronyHankelMatrix s P *ᵥ (fun r : Fin W ↦ q.coeff r.1)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = (pronyHankelMatrix s P)⁻¹ *ᵥ
            (pronyHankelMatrix s P *ᵥ (fun r : Fin W ↦ (pronyLocatorPoly P).coeff r.1)) := by
          rw [hmul_eq]
      _ = ((pronyHankelMatrix s P)⁻¹ * pronyHankelMatrix s P) *ᵥ
            (fun r : Fin W ↦ (pronyLocatorPoly P).coeff r.1) :=
          Matrix.mulVec_mulVec _ _ _
      _ = (1 : Matrix (Fin W) (Fin W) ℝ) *ᵥ
            (fun r : Fin W ↦ (pronyLocatorPoly P).coeff r.1) := by
          rw [Matrix.nonsing_inv_mul _ hunit]
      _ = fun r : Fin W ↦ (pronyLocatorPoly P).coeff r.1 := Matrix.one_mulVec _
  ext n
  rcases lt_trichotomy n W with hn | hEq | hn
  · exact congrFun hcoeff_vec ⟨n, hn⟩
  · rw [hEq]
    have hqW : q.coeff W = 1 := by simpa [hq_deg] using hq_monic.coeff_natDegree
    have hPW : (pronyLocatorPoly P).coeff W = 1 := by
      simpa [natDegree_pronyLocatorPoly P] using (pronyLocatorPoly_monic P).coeff_natDegree
    rw [hqW, hPW]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hq_deg]; exact hn),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pronyLocatorPoly]; exact hn)]

/-- **Uniqueness of the Prony Locator Polynomial from $2W$ Consecutive Moments**:
when $s_1, \dots, s_W > 0$ and $P_1, \dots, P_W$ are distinct, any support tuple $Q$ with the same
$2W$ consecutive moments $m_0, \dots, m_{2W-1}$ has the exact same Prony locator polynomial
$\Lambda_Q(X) = \Lambda_P(X)$. -/
theorem pronyLocatorPoly_eq_of_moments_eq {W : ℕ} {s P Q : Fin W → ℝ}
    (hs : IsPositiveSpectrum s) (hP : Function.Injective P)
    (hmom : ∀ k < 2 * W, pronyMoment s Q k = pronyMoment s P k) :
    pronyLocatorPoly Q = pronyLocatorPoly P := by
  have hH : pronyHankelMatrix s P = pronyHankelMatrix s Q := by
    ext k r
    simp only [pronyHankelMatrix, Matrix.of_apply]
    exact (hmom (k.1 + r.1) (by omega)).symm
  refine pronyLocatorPoly_eq_of_hankel_eq hs hP (pronyLocatorPoly_monic Q)
    (natDegree_pronyLocatorPoly Q) ?_
  rw [hH, pronyHankelMatrix_mulVec_locatorCoeff s Q]
  ext k
  rw [hmom (k.1 + W) (by omega)]

/-- Helper: polynomial evaluation against a discrete measure supported on `W` points depends only
on the first `N` moments whenever `f.natDegree < N`. -/
private lemma sum_mul_eval_eq_sum_coeff_mul_pronyMoment {W : ℕ} (s P : Fin W → ℝ)
    (N : ℕ) (f : ℝ[X]) (hf : f.natDegree < N) :
    ∑ j : Fin W, s j * f.eval (P j) =
      ∑ k ∈ Finset.range N, f.coeff k * pronyMoment s P k := by
  have heval : ∀ x : ℝ, f.eval x = ∑ k ∈ Finset.range N, f.coeff k * x ^ k :=
    Polynomial.eval_eq_sum_range' hf
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold pronyMoment
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Helper: `natDegree` of a product of linear factors $\prod_{j \in S} (X - C (v_j))$ is at most
`S.card`. -/
private lemma natDegree_prod_X_sub_C_le {ι : Type*} (S : Finset ι) (v : ι → ℝ) :
    (∏ j ∈ S, (X - C (v j))).natDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc ((X - C (v a)) * ∏ j ∈ s, (X - C (v j))).natDegree
        ≤ (X - C (v a)).natDegree + (∏ j ∈ s, (X - C (v j))).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + s.card := by
          rw [Polynomial.natDegree_X_sub_C]
          omega
      _ = s.card + 1 := add_comm 1 s.card

/-- Helper: evaluating $\prod_{j \in S} (X - C (v_j))$ at `x` yields $\prod_{j \in S} (x - v_j)$. -/
private lemma eval_prod_X_sub_C {ι : Type*} (S : Finset ι) (v : ι → ℝ) (x : ℝ) :
    (∏ j ∈ S, (X - C (v j))).eval x = ∏ j ∈ S, (x - v j) := by
  simp [Polynomial.eval_prod]

/-- **Prony's Moment Uniqueness Theorem**:
If $P_1, \dots, P_W \in \mathbb{R}$ are pairwise distinct (`Function.Injective P`) with nonzero
weights $s_1, \dots, s_W \neq 0$, and another weighted tuple $(Q, t)$ matches all $2W$ consecutive
moments $\sum_{j=1}^W s_j P_j^k = \sum_{j=1}^W t_j Q_j^k$ for $k = 0, \dots, 2W - 1$, then there
exists a permutation $\sigma : \mathrm{Equiv.Perm}(\mathrm{Fin}\, W)$ such that $Q \circ \sigma = P$
and $t \circ \sigma = s$. -/
theorem prony_moment_uniqueness {W : ℕ} {s P t Q : Fin W → ℝ}
    (hs : ∀ j : Fin W, s j ≠ 0) (hP : Function.Injective P)
    (hmom : ∀ k < 2 * W, pronyMoment t Q k = pronyMoment s P k) :
    ∃ σ : Equiv.Perm (Fin W), (∀ j : Fin W, Q (σ j) = P j) ∧ (∀ j : Fin W, t (σ j) = s j) := by
  have hpoly_eq : ∀ f : ℝ[X], f.natDegree < 2 * W →
      ∑ j : Fin W, t j * f.eval (Q j) = ∑ j : Fin W, s j * f.eval (P j) := by
    intro f hf
    rw [sum_mul_eval_eq_sum_coeff_mul_pronyMoment t Q (2 * W) f hf,
        sum_mul_eval_eq_sum_coeff_mul_pronyMoment s P (2 * W) f hf]
    refine Finset.sum_congr rfl fun k hk ↦ by rw [hmom k (Finset.mem_range.mp hk)]
  have hex_root : ∀ i : Fin W, ∃ m : Fin W, Q m = P i := by
    intro i
    have hW_pos : 0 < W := Fin.pos i
    let p₁ : ℝ[X] := ∏ j ∈ Finset.univ.erase i, (X - C (P j))
    let p₂ : ℝ[X] := ∏ m : Fin W, (X - C (Q m))
    let f : ℝ[X] := p₁ * p₂
    have hf_deg : f.natDegree < 2 * W := by
      have hdeg : f.natDegree ≤ (Finset.univ.erase i).card + (Finset.univ : Finset (Fin W)).card :=
        Polynomial.natDegree_mul_le.trans
          (add_le_add (natDegree_prod_X_sub_C_le _ _) (natDegree_prod_X_sub_C_le _ _))
      have hcard1 : (Finset.univ.erase i).card = W - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hcard2 : (Finset.univ : Finset (Fin W)).card = W := by
        rw [Finset.card_univ, Fintype.card_fin]
      omega
    have hQ_zero : ∀ m : Fin W, f.eval (Q m) = 0 := by
      intro m
      simp only [f, p₁, p₂, Polynomial.eval_mul, eval_prod_X_sub_C]
      refine mul_eq_zero_of_right _ ?_
      exact Finset.prod_eq_zero (Finset.mem_univ m) (sub_self (Q m))
    have hP_zero : ∀ j : Fin W, j ≠ i → f.eval (P j) = 0 := by
      intro j hji
      simp only [f, p₁, p₂, Polynomial.eval_mul, eval_prod_X_sub_C]
      refine mul_eq_zero_of_left ?_ _
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (sub_self (P j))
    have hsum := hpoly_eq f hf_deg
    have hLHS : ∑ m : Fin W, t m * f.eval (Q m) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by rw [hQ_zero m, mul_zero]
    have hRHS : ∑ j : Fin W, s j * f.eval (P j) = s i * f.eval (P i) :=
      Finset.sum_eq_single i (fun j _ hji ↦ by rw [hP_zero j hji, mul_zero])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)
    rw [hLHS, hRHS] at hsum
    have hfeval : f.eval (P i) =
        (∏ j ∈ Finset.univ.erase i, (P i - P j)) * (∏ m : Fin W, (P i - Q m)) := by
      simp [f, p₁, p₂, Polynomial.eval_mul, eval_prod_X_sub_C]
    rw [hfeval, ← mul_assoc] at hsum
    have hprod_ne : ∏ j ∈ Finset.univ.erase i, (P i - P j) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      exact sub_ne_zero.mpr (fun heq ↦ hji (hP heq).symm)
    have hQ_prod : ∏ m : Fin W, (P i - Q m) = 0 := by
      rcases mul_eq_zero.mp hsum.symm with h1 | h2
      · exact (mul_ne_zero (hs i) hprod_ne h1).elim
      · exact h2
    obtain ⟨m, _, hm⟩ := Finset.prod_eq_zero_iff.mp hQ_prod
    exact ⟨m, (sub_eq_zero.mp hm).symm⟩
  choose g hg using hex_root
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ h12
    apply hP
    rw [← hg i₁, ← hg i₂, h12]
  let σ : Equiv.Perm (Fin W) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hQσ : ∀ i : Fin W, Q (σ i) = P i := hg
  refine ⟨σ, hQσ, ?_⟩
  intro i
  have hW_pos : 0 < W := Fin.pos i
  let p₁ : ℝ[X] := ∏ j ∈ Finset.univ.erase i, (X - C (P j))
  have hp₁_deg : p₁.natDegree < 2 * W := by
    have hdeg : p₁.natDegree ≤ (Finset.univ.erase i).card :=
      natDegree_prod_X_sub_C_le (Finset.univ.erase i) P
    have hcard : (Finset.univ.erase i).card = W - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hp₁_zero : ∀ j : Fin W, j ≠ i → p₁.eval (P j) = 0 := by
    intro j hji
    simp only [p₁, eval_prod_X_sub_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) (sub_self (P j))
  have hsum := hpoly_eq p₁ hp₁_deg
  have hLHS : ∑ m : Fin W, t m * p₁.eval (Q m) = t (σ i) * p₁.eval (P i) := by
    rw [← Equiv.sum_comp σ (fun m ↦ t m * p₁.eval (Q m))]
    simp_rw [hQσ]
    exact Finset.sum_eq_single i (fun j _ hji ↦ by rw [hp₁_zero j hji, mul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)
  have hRHS : ∑ j : Fin W, s j * p₁.eval (P j) = s i * p₁.eval (P i) :=
    Finset.sum_eq_single i (fun j _ hji ↦ by rw [hp₁_zero j hji, mul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)
  rw [hLHS, hRHS] at hsum
  have hprod_ne : p₁.eval (P i) ≠ 0 := by
    simp only [p₁, eval_prod_X_sub_C]
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero.mpr (fun heq ↦ hji (hP heq).symm)
  exact mul_right_cancel₀ hprod_ne hsum

/-- Specializing `prony_moment_uniqueness` to known weights `t = s`: the Stage-1 moments uniquely
determine `Q` up to a weight-preserving permutation `σ` (`s ∘ σ = s` and `Q = P ∘ σ`). -/
theorem prony_moment_uniqueness_same_weights {W : ℕ} {s P Q : Fin W → ℝ}
    (hs : IsPositiveSpectrum s) (hP : Function.Injective P)
    (hmom : ∀ k < 2 * W, pronyMoment s Q k = pronyMoment s P k) :
    ∃ σ : Equiv.Perm (Fin W), (∀ j : Fin W, s (σ j) = s j) ∧ (∀ j : Fin W, Q j = P (σ j)) := by
  obtain ⟨τ, hQτ, hsτ⟩ := prony_moment_uniqueness (fun j ↦ (hs j).ne') hP hmom
  refine ⟨τ.symm, ?_, ?_⟩
  · intro j
    have h := hsτ (τ.symm j)
    simpa using h.symm
  · intro j
    have h := hQτ (τ.symm j)
    simpa using h

/-! ### Section 2.4: Stage 2 Vandermonde-Diagonal Linear System -/

/-- Stage-2 observation at `stage2Vector r ℓ k = r ℓ + k • r 0` equals
$\sum_{j=1}^W s_j P_{j,1}^k P_{j,\ell}$ (Section 3.1, Stage 2, p. 4). -/
theorem polychromaticObs_stage2Vector {W d : ℕ} [NeZero d] (s : Fin W → ℝ)
    (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x : Fin W → EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) (k : Fin W) :
    polychromaticObs s x (stage2Vector r ℓ k) =
      ∑ j : Fin W, s j * (expNegInner r x j 0) ^ k.1 * expNegInner r x j ℓ := by
  rw [polychromaticObs_def]
  unfold stage2Vector expNegInner
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, neg_add, Real.exp_add,
    ← Real.exp_nat_mul]
  ring_nf

/-- The transposed Vandermonde matrix $U_{k,j} = P_{j,1}^k$ from Equation (p. 5, line 219) in
Stage 2 of the proof of Lemma 1. -/
def stage2VandermondeTranspose {W : ℕ} (P₁ : Fin W → ℝ) : Matrix (Fin W) (Fin W) ℝ :=
  (Matrix.vandermonde P₁)ᵀ

/-- Entrywise evaluation of `stage2VandermondeTranspose`. -/
@[simp]
lemma stage2VandermondeTranspose_apply {W : ℕ} (P₁ : Fin W → ℝ) (k j : Fin W) :
    stage2VandermondeTranspose P₁ k j = (P₁ j) ^ k.1 := by
  simp [stage2VandermondeTranspose, Matrix.vandermonde_apply]

/-- The Stage-2 coefficient matrix $V = U \cdot \mathrm{diag}(s_1, \dots, s_W)$ with entries
$V_{k,j} = s_j P_{j,1}^k$ from Equations (p. 5, lines 197–220). -/
def stage2SystemMatrix {W : ℕ} (s P₁ : Fin W → ℝ) : Matrix (Fin W) (Fin W) ℝ :=
  stage2VandermondeTranspose P₁ * Matrix.diagonal s

/-- Entrywise evaluation of `stage2SystemMatrix`: $V_{k,j} = s_j P_{j,1}^k$. -/
@[simp]
lemma stage2SystemMatrix_apply {W : ℕ} (s P₁ : Fin W → ℝ) (k j : Fin W) :
    stage2SystemMatrix s P₁ k j = s j * (P₁ j) ^ k.1 := by
  simp [stage2SystemMatrix, Matrix.mul_diagonal, mul_comm]

/-- Stage-2 linear system identity $V P_{\cdot,\ell} = y^{(\ell)}$ (Section 3.1, p. 5, lines
195–208). -/
theorem stage2SystemMatrix_mulVec_expNegInner {W d : ℕ} [NeZero d] (s : Fin W → ℝ)
    (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x : Fin W → EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) (k : Fin W) :
    (stage2SystemMatrix s (fun j ↦ expNegInner r x j 0) *ᵥ
      (fun j ↦ expNegInner r x j ℓ)) k =
      polychromaticObs s x (stage2Vector r ℓ k) := by
  rw [polychromaticObs_stage2Vector]
  simp [Matrix.mulVec, dotProduct]

/-- **Determinant formula for the Stage-2 system matrix $V$** (Section 3.1, p. 5, lines 223–225):
$$\det(V) = \det(U) \cdot \left(\prod_{j=1}^W s_j\right)
  = \left(\prod_{1 \le a < b \le W} (P_{b,1} - P_{a,1})\right)
    \cdot \left(\prod_{j=1}^W s_j\right).$$ -/
theorem det_stage2SystemMatrix {W : ℕ} (s P₁ : Fin W → ℝ) :
    (stage2SystemMatrix s P₁).det =
      (∏ i : Fin W, ∏ j ∈ Finset.Ioi i, (P₁ j - P₁ i)) * (∏ j : Fin W, s j) := by
  unfold stage2SystemMatrix stage2VandermondeTranspose
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_vandermonde, Matrix.det_diagonal]

/-- When $P_{1,1}, \dots, P_{W,1}$ are distinct and $s_1, \dots, s_W > 0$,
$\det(V) \neq 0$ (Section 3.1, p. 5, lines 225–226). -/
theorem det_stage2SystemMatrix_ne_zero {W : ℕ} {s P₁ : Fin W → ℝ}
    (hs : IsPositiveSpectrum s) (hP₁ : Function.Injective P₁) :
    (stage2SystemMatrix s P₁).det ≠ 0 := by
  unfold stage2SystemMatrix stage2VandermondeTranspose
  rw [Matrix.det_mul, Matrix.det_transpose]
  refine mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hP₁) ?_
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hs j).ne'

/-- When $P_{1,1}, \dots, P_{W,1}$ are distinct and $s_1, \dots, s_W > 0$, the Stage-2 matrix
$V$ is invertible (`IsUnit V.det`). -/
theorem isUnit_det_stage2SystemMatrix {W : ℕ} {s P₁ : Fin W → ℝ}
    (hs : IsPositiveSpectrum s) (hP₁ : Function.Injective P₁) :
    IsUnit (stage2SystemMatrix s P₁).det :=
  isUnit_iff_ne_zero.mpr (det_stage2SystemMatrix_ne_zero hs hP₁)

/-- When $P_{1,1}, \dots, P_{W,1}$ are distinct and $s_1, \dots, s_W > 0$, multiplication by the
Stage-2 matrix $V$ is injective (`V *ᵥ v₁ = V *ᵥ v₂ → v₁ = v₂`). -/
theorem stage2SystemMatrix_mulVec_injective {W : ℕ} {s P₁ : Fin W → ℝ}
    (hs : IsPositiveSpectrum s) (hP₁ : Function.Injective P₁) :
    Function.Injective (stage2SystemMatrix s P₁).mulVec := by
  intro v₁ v₂ h12
  have hunit := isUnit_det_stage2SystemMatrix hs hP₁
  calc v₁ = (1 : Matrix (Fin W) (Fin W) ℝ) *ᵥ v₁ := (Matrix.one_mulVec v₁).symm
    _ = ((stage2SystemMatrix s P₁)⁻¹ * stage2SystemMatrix s P₁) *ᵥ v₁ := by
          rw [Matrix.nonsing_inv_mul _ hunit]
    _ = (stage2SystemMatrix s P₁)⁻¹ *ᵥ (stage2SystemMatrix s P₁ *ᵥ v₁) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    _ = (stage2SystemMatrix s P₁)⁻¹ *ᵥ (stage2SystemMatrix s P₁ *ᵥ v₂) := by rw [h12]
    _ = ((stage2SystemMatrix s P₁)⁻¹ * stage2SystemMatrix s P₁) *ᵥ v₂ :=
          Matrix.mulVec_mulVec _ _ _
    _ = (1 : Matrix (Fin W) (Fin W) ℝ) *ᵥ v₂ := by rw [Matrix.nonsing_inv_mul _ hunit]
    _ = v₂ := Matrix.one_mulVec v₂

/-- Explicit Stage-2 linear system inversion formula:
$P_{\cdot,\ell} = V^{-1} y^{(\ell)}$ (Section 3.1, p. 5, line 229). -/
theorem stage2_explicit_inversion {W d : ℕ} [NeZero d] {s : Fin W → ℝ}
    (hs : IsPositiveSpectrum s) (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x : Fin W → EuclideanSpace ℝ (Fin d))
    (hdist : Function.Injective (fun j : Fin W ↦ ⟪r 0, x j⟫)) (ℓ : Fin d) :
    (fun j : Fin W ↦ expNegInner r x j ℓ) =
      (stage2SystemMatrix s (fun j ↦ expNegInner r x j 0))⁻¹ *ᵥ
        (fun k : Fin W ↦ polychromaticObs s x (stage2Vector r ℓ k)) := by
  have hP₁ : Function.Injective (fun j : Fin W ↦ expNegInner r x j 0) :=
    (expNegInner_first_injective_iff r x).mpr hdist
  have hunit := isUnit_det_stage2SystemMatrix hs hP₁
  have hsys : (fun k : Fin W ↦ polychromaticObs s x (stage2Vector r ℓ k)) =
      stage2SystemMatrix s (fun j ↦ expNegInner r x j 0) *ᵥ
        (fun j ↦ expNegInner r x j ℓ) := by
    ext k
    exact (stage2SystemMatrix_mulVec_expNegInner s r x ℓ k).symm
  rw [hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-! ### Section 2.5: Lemma 1 -/

/-- **Stage-2 Uniqueness Given Stage-1 Projections (Second half of Lemma 1)**:
If $\langle r_1, x_1 \rangle, \dots, \langle r_1, x_W \rangle$ are distinct and `x'` has the same
first-column projections $\langle r_1, x'_j \rangle = \langle r_1, x_j \rangle$ and the same
Stage-2 measurements as `x`, then $\langle r_\ell, x'_j \rangle = \langle r_\ell, x_j \rangle$
for all $\ell \in [d]$ and $j \in [W]$. -/
theorem lemma_1_stage2_given_stage1 {W d : ℕ} [NeZero d] {s : Fin W → ℝ}
    (hs : IsPositiveSpectrum s) (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x x' : Fin W → EuclideanSpace ℝ (Fin d))
    (hdist : Function.Injective (fun j : Fin W ↦ ⟪r 0, x j⟫))
    (hstage1 : ∀ j : Fin W, ⟪r 0, x' j⟫ = ⟪r 0, x j⟫)
    (hobs : polychromaticForward s (measurementEnsemble W r) x' =
      polychromaticForward s (measurementEnsemble W r) x) :
    ∀ (ℓ : Fin d) (j : Fin W), ⟪r ℓ, x' j⟫ = ⟪r ℓ, x j⟫ := by
  intro ℓ
  by_cases hℓ : ℓ.1 = 0
  · have hℓ0 : ℓ = 0 := Fin.ext hℓ
    subst hℓ0
    exact hstage1
  · have hℓ_pos : 0 < ℓ.1 := Nat.pos_of_ne_zero hℓ
    have hP₁ : Function.Injective (fun j : Fin W ↦ expNegInner r x j 0) :=
      (expNegInner_first_injective_iff r x).mpr hdist
    have hP₁_eq : (fun j : Fin W ↦ expNegInner r x' j 0) =
        (fun j : Fin W ↦ expNegInner r x j 0) := by
      ext j
      rw [expNegInner_eq_iff]
      exact hstage1 j
    have hsys_eq :
        stage2SystemMatrix s (fun j ↦ expNegInner r x j 0) *ᵥ
          (fun j ↦ expNegInner r x' j ℓ) =
        stage2SystemMatrix s (fun j ↦ expNegInner r x j 0) *ᵥ
          (fun j ↦ expNegInner r x j ℓ) := by
      ext k
      have h1 := stage2SystemMatrix_mulVec_expNegInner s r x' ℓ k
      rw [hP₁_eq] at h1
      rw [h1, stage2SystemMatrix_mulVec_expNegInner]
      have hk := congrFun hobs (stage2Index ℓ hℓ_pos k)
      simpa [polychromaticForward_eq_polychromaticObs, measurementEnsemble_stage2Index] using hk
    have hPℓ_eq := stage2SystemMatrix_mulVec_injective hs hP₁ hsys_eq
    intro j
    have hj := congrFun hPℓ_eq j
    rwa [expNegInner_eq_iff] at hj

/-- **Lemma 1 (`\label{lem_1}`, General Weight-Preserving Permutation Form)**:
If the scalars $\langle r_1, x_1 \rangle, \dots, \langle r_1, x_W \rangle$ are distinct, then
any signal tuple `x'` producing the same measurements on the ensemble
`\eqref{eq:measurement-ensemble}` satisfies
$\langle r_\ell, x'_j \rangle = \langle r_\ell, x_{\sigma(j)} \rangle$ for all
$\ell \in [d]$ and $j \in [W]$, for a single global wavelength permutation
$\sigma \in \mathrm{Equiv.Perm}(\mathrm{Fin}\, W)$ preserving the spectral weights
($s \circ \sigma = s$). -/
theorem lemma_1_innerProducts_unique_up_to_perm {W d : ℕ} [NeZero d] {s : Fin W → ℝ}
    (hs : IsPositiveSpectrum s) (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x x' : Fin W → EuclideanSpace ℝ (Fin d))
    (hdist : Function.Injective (fun j : Fin W ↦ ⟪r 0, x j⟫))
    (hobs : polychromaticForward s (measurementEnsemble W r) x' =
      polychromaticForward s (measurementEnsemble W r) x) :
    ∃ σ : Equiv.Perm (Fin W),
      (∀ j : Fin W, s (σ j) = s j) ∧
      (∀ (ℓ : Fin d) (j : Fin W), ⟪r ℓ, x' j⟫ = ⟪r ℓ, x (σ j)⟫) := by
  have hP₁ : Function.Injective (fun j : Fin W ↦ expNegInner r x j 0) :=
    (expNegInner_first_injective_iff r x).mpr hdist
  have hmom := pronyMoment_eq_of_stage1_eq s r x x' (fun k ↦ congrFun hobs (stage1Index d k))
  obtain ⟨σ, hsσ, hPσ⟩ := prony_moment_uniqueness_same_weights hs hP₁ hmom
  refine ⟨σ, hsσ, ?_⟩
  have hdistσ : Function.Injective (fun j : Fin W ↦ ⟪r 0, (x ∘ σ) j⟫) :=
    hdist.comp σ.injective
  have hstage1σ : ∀ j : Fin W, ⟪r 0, x' j⟫ = ⟪r 0, (x ∘ σ) j⟫ := by
    intro j
    have hj := hPσ j
    rwa [expNegInner_eq_iff] at hj
  have hobsσ : polychromaticForward s (measurementEnsemble W r) x' =
      polychromaticForward s (measurementEnsemble W r) (x ∘ σ) := by
    rw [hobs, polychromaticForward_comp_perm s (measurementEnsemble W r) x σ hsσ]
  exact lemma_1_stage2_given_stage1 hs r (x ∘ σ) x' hdistσ hstage1σ hobsσ

/-- **Lemma 1 (`\label{lem_1}`, Strict Ordered-Tuple Form under Distinct Spectral Weights)**:
When the spectral sensitivity coefficients $s_1, \dots, s_W$ are distinct (`Function.Injective s`),
any weight-preserving permutation is the identity, so distinctness of
$\langle r_1, x_1 \rangle, \dots, \langle r_1, x_W \rangle$ guarantees strict ordered-tuple
recovery $\langle r_\ell, x'_j \rangle = \langle r_\ell, x_j \rangle$ for all $\ell \in [d]$ and
$j \in [W]$. -/
theorem lemma_1_of_injective_spectrum {W d : ℕ} [NeZero d] {s : Fin W → ℝ}
    (hs : IsPositiveSpectrum s) (hs_inj : Function.Injective s)
    (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x x' : Fin W → EuclideanSpace ℝ (Fin d))
    (hdist : Function.Injective (fun j : Fin W ↦ ⟪r 0, x j⟫))
    (hobs : polychromaticForward s (measurementEnsemble W r) x' =
      polychromaticForward s (measurementEnsemble W r) x) :
    ∀ (ℓ : Fin d) (j : Fin W), ⟪r ℓ, x' j⟫ = ⟪r ℓ, x j⟫ := by
  obtain ⟨σ, hsσ, hinner⟩ := lemma_1_innerProducts_unique_up_to_perm hs r x x' hdist hobs
  intro ℓ j
  have hσj : σ j = j := hs_inj (hsσ j)
  rw [hinner ℓ j, hσj]

/-- Helper: any strictly monotone map `f : Fin W → Fin W` satisfies `j ≤ f j`. -/
private lemma le_apply_of_strictMono {W : ℕ} {f : Fin W → Fin W}
    (hf : StrictMono f) (j : Fin W) : j ≤ f j := by
  have hnat : ∀ n : ℕ, (hn : n < W) → n ≤ (f ⟨n, hn⟩).1 := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hlt : (⟨n, by omega⟩ : Fin W) < ⟨n + 1, hn⟩ := by simp [Fin.lt_def]
      have hflt : (f ⟨n, by omega⟩).1 < (f ⟨n + 1, hn⟩).1 := hf hlt
      have hle := ih (by omega)
      omega
  exact hnat j.1 j.2

/-- **Lemma 1 (`\label{lem_1}`, Strict Ordered-Tuple Form under Ordered First-Column Projections)**:
For arbitrary positive spectral weights $s_1, \dots, s_W > 0$, if the wavelength indices are
ordered so that $\langle r_1, x_1 \rangle < \dots < \langle r_1, x_W \rangle$ (`StrictMono`),
then the measurement ensemble `\eqref{eq:measurement-ensemble}` uniquely recovers the ordered
matrix of inner products $\langle r_\ell, x'_j \rangle = \langle r_\ell, x_j \rangle$ for all
$\ell \in [d]$ and $j \in [W]$. -/
theorem lemma_1_of_strictMono {W d : ℕ} [NeZero d] {s : Fin W → ℝ}
    (hs : IsPositiveSpectrum s) (r : Fin d → EuclideanSpace ℝ (Fin d))
    (x x' : Fin W → EuclideanSpace ℝ (Fin d))
    (hmono : StrictMono (fun j : Fin W ↦ ⟪r 0, x j⟫))
    (hmono' : StrictMono (fun j : Fin W ↦ ⟪r 0, x' j⟫))
    (hobs : polychromaticForward s (measurementEnsemble W r) x' =
      polychromaticForward s (measurementEnsemble W r) x) :
    ∀ (ℓ : Fin d) (j : Fin W), ⟪r ℓ, x' j⟫ = ⟪r ℓ, x j⟫ := by
  obtain ⟨σ, _, hinner⟩ := lemma_1_innerProducts_unique_up_to_perm hs r x x' hmono.injective hobs
  have hσ_mono : StrictMono σ := by
    intro i j hij
    have hlt := hmono' hij
    dsimp at hlt
    rw [hinner 0 i, hinner 0 j] at hlt
    exact hmono.lt_iff_lt.mp hlt
  have hσ_symm_mono : StrictMono σ.symm := by
    intro i j hij
    rw [← hσ_mono.lt_iff_lt]
    simpa using hij
  have hσ_id : ∀ j : Fin W, σ j = j := by
    intro j
    refine le_antisymm ?_ (le_apply_of_strictMono hσ_mono j)
    have h := le_apply_of_strictMono hσ_symm_mono (σ j)
    simpa using h
  intro ℓ j
  rw [hinner ℓ j, hσ_id j]

end Papers.arxiv_2609_23040

end
