module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Xu, Pierfrancesco Beneventano, Isaac
   Chuang, Liu Ziyin, "Does SGD Seek Flatness or Sharpness? An Exactly Solvable Model",
   arXiv:2602.05065 (v1), https://arxiv.org/abs/2602.05065. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Core Definitions for Deep Linear Network Sharpness and Fluctuation

This module defines the mathematical objects for the deep linear network model of
Xu, Beneventano, Chuang, and Ziyin, *Does SGD Seek Flatness or Sharpness? An Exactly Solvable
Model* (`arXiv:2602.05065v1`): weight tuples, layer prefix/suffix products, matrix rescaling
symmetries, the canonical Hessian and trace sharpness, spectral extrema and condition numbers,
deep linear network sharpness and gradient fluctuation functionals, and the closed-form SGD and
minimal sharpness formulas.

## Main declarations

- `WeightTuple`, `prefixProd`, `suffixProd`, `networkMap`: `D`-layer linear network weight
  collections and ordered matrix products.
- `rescaleWeights`, `networkMap_rescaleWeights`: internal matrix rescaling symmetry (Section 3.1).
- `mseLoss`, `linearNetLoss`, `hessianMatrix`, `sharpness`: MSE loss, canonical second Fréchet
  derivative Hessian, and Hessian-trace sharpness (Definition 1).
- `maxEig`, `minEig`, `condNum`, `sharpness_bounds_maxEig`: extremal eigenvalues, condition
  number, and trace–spectral-radius bounds `T / d ≤ λ_max ≤ T`.
- `linearNetSharpness`, `linearNetFluctuation`, `hessianQuadForm`: deep linear network sharpness,
  gradient fluctuation at a global minimum, and Hessian quadratic form.
- `sgdSharpnessFormula`, `minSharpnessFormula`: closed-form sharpness expressions in Theorem 1.

## Source correspondence

- `main.tex` (arXiv:2602.05065v1), Section 3.1–3.4:
  Definition 1 (`main.tex:229-231`), eq. (220–221), eq. (234), eq. (323), eq. (329),
  eq. (634), eq. (901).

## Formalization Notes

None in this definitions module.
-/

public section

namespace Papers.arxiv_2602_05065

open Matrix
open scoped MatrixOrder

/-! ### Deep linear network weights and products -/

/-- A collection of `D` weight matrices for a `D`-layer linear network with layer widths given by
`dims : ℕ → ℕ`, where layer `k : Fin D` maps `ℝ^(dims k)` to `ℝ^(dims (k + 1))`. -/
abbrev WeightTuple (D : ℕ) (dims : ℕ → ℕ) :=
  (k : Fin D) → Matrix (Fin (dims (k.val + 1))) (Fin (dims k.val)) ℝ

/-- Ordered product `W_{k-1} ⋯ W_1` of the first `k` layers (`0 ≤ k ≤ D`). -/
def prefixProdAux {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) :
    (k : ℕ) → k ≤ D → Matrix (Fin (dims k)) (Fin (dims 0)) ℝ
  | 0, _ => 1
  | k + 1, hk => W ⟨k, hk⟩ * prefixProdAux W k (Nat.le_of_lt hk)

/-- Ordered product `W_D ⋯ W_{k+1}` of the layers strictly after index `k` (`0 ≤ k ≤ D`). -/
def suffixProdAux {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) :
    (k : ℕ) → k ≤ D → Matrix (Fin (dims D)) (Fin (dims k)) ℝ
  | k, hk =>
    if hlt : k < D then
      suffixProdAux W (k + 1) hlt * W ⟨k, hlt⟩
    else
      have hEq : k = D := Nat.le_antisymm hk (Nat.not_lt.mp hlt)
      hEq ▸ (1 : Matrix (Fin (dims D)) (Fin (dims D)) ℝ)
termination_by k => D - k

/-- Prefix product `B_k = W_{k-1} ⋯ W_1` before layer `k : Fin D` (with `B_0 = I_{d_x}`). -/
def prefixProd {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) (k : Fin D) :
    Matrix (Fin (dims k.val)) (Fin (dims 0)) ℝ :=
  prefixProdAux W k.val (Nat.le_of_lt k.isLt)

/-- Suffix product `A_k = W_D ⋯ W_{k+1}` after layer `k : Fin D` (with `A_{D-1} = I_{d_y}`). -/
def suffixProd {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) (k : Fin D) :
    Matrix (Fin (dims D)) (Fin (dims (k.val + 1))) ℝ :=
  suffixProdAux W (k.val + 1) k.isLt

/-- The end-to-end linear map `W_D ⋯ W_1 : ℝ^(dims 0) → ℝ^(dims D)` of the network. -/
def networkMap {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) :
    Matrix (Fin (dims D)) (Fin (dims 0)) ℝ :=
  prefixProdAux W D le_rfl

@[simp]
lemma prefixProdAux_zero {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) (h : 0 ≤ D) :
    prefixProdAux W 0 h = 1 := by rfl

@[simp]
lemma prefixProdAux_succ {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) (k : ℕ)
    (hk : k + 1 ≤ D) :
    prefixProdAux W (k + 1) hk = W ⟨k, hk⟩ * prefixProdAux W k (Nat.le_of_lt hk) := by rfl

@[simp]
lemma suffixProdAux_self {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) :
    suffixProdAux W D le_rfl = 1 := by
  rw [suffixProdAux]
  simp

lemma suffixProdAux_lt {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) {k : ℕ} (hlt : k < D) :
    suffixProdAux W k (Nat.le_of_lt hlt) = suffixProdAux W (k + 1) hlt * W ⟨k, hlt⟩ := by
  rw [suffixProdAux]
  exact dite_eq_left hlt

lemma prefixProd_def {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) (k : Fin D) :
    prefixProd W k = prefixProdAux W k.val (Nat.le_of_lt k.isLt) := by rfl

lemma suffixProd_def {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) (k : Fin D) :
    suffixProd W k = suffixProdAux W (k.val + 1) k.isLt := by rfl

lemma networkMap_def {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) :
    networkMap W = prefixProdAux W D le_rfl := by rfl

@[simp]
lemma prefixProd_zero {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) (hD : 0 < D) :
    prefixProd W ⟨0, hD⟩ = 1 := by rfl

@[simp]
lemma suffixProd_last {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple (D + 1) dims) :
    suffixProd W ⟨D, Nat.lt_succ_self D⟩ = 1 := by
  rw [suffixProd_def]
  exact suffixProdAux_self W

lemma suffixProdAux_mul_prefixProdAux {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims) :
    ∀ (k : ℕ) (hk : k ≤ D),
      suffixProdAux W k hk * prefixProdAux W k hk = networkMap W := by
  intro k hk
  induction h : D - k generalizing k with
  | zero =>
    have hEq : k = D := by omega
    subst hEq
    rw [suffixProdAux_self, Matrix.one_mul, networkMap_def]
  | succ m ih =>
    have hlt : k < D := by omega
    rw [suffixProdAux_lt W hlt, Matrix.mul_assoc]
    have hstep : W ⟨k, hlt⟩ * prefixProdAux W k hk = prefixProdAux W (k + 1) hlt := by rfl
    rw [hstep]
    exact ih (k + 1) hlt (by omega)

/-- For every layer `k : Fin D`, `A_k W_k B_k = W_D ⋯ W_1`. -/
theorem suffixProd_mul_weight_mul_prefixProd {D : ℕ} {dims : ℕ → ℕ}
    (W : WeightTuple D dims) (k : Fin D) :
    suffixProd W k * W k * prefixProd W k = networkMap W := by
  rw [suffixProd_def, prefixProd_def, Matrix.mul_assoc]
  have hstep : W k * prefixProdAux W k.val (Nat.le_of_lt k.isLt) =
      prefixProdAux W (k.val + 1) k.isLt := by rfl
  rw [hstep]
  exact suffixProdAux_mul_prefixProdAux W (k.val + 1) k.isLt

lemma prefixProdAux_congr {D : ℕ} {dims : ℕ → ℕ} {W W' : WeightTuple D dims}
    (k : ℕ) (hk : k ≤ D) (h : ∀ j : Fin D, j.val < k → W j = W' j) :
    prefixProdAux W k hk = prefixProdAux W' k hk := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [prefixProdAux_succ]
    rw [h ⟨m, hk⟩ (Nat.lt_succ_self m),
      ih (Nat.le_of_lt hk) (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))]

lemma suffixProdAux_congr {D : ℕ} {dims : ℕ → ℕ} {W W' : WeightTuple D dims}
    (k : ℕ) (hk : k ≤ D) (h : ∀ j : Fin D, k ≤ j.val → W j = W' j) :
    suffixProdAux W k hk = suffixProdAux W' k hk := by
  induction hd : D - k generalizing k with
  | zero =>
    have hEq : k = D := by omega
    subst hEq
    simp [suffixProdAux_self]
  | succ m ih =>
    have hlt : k < D := by omega
    rw [suffixProdAux_lt W hlt, suffixProdAux_lt W' hlt, h ⟨k, hlt⟩ le_rfl]
    rw [ih (k + 1) hlt (fun j hj ↦ h j (Nat.le_of_succ_le hj)) (by omega)]

/-- Matrix rescaling symmetry at internal boundary between layers `i` and `i + 1`:
replaces `W_{i+1} ↦ W_{i+1} A` and `W_i ↦ A⁻¹ W_i` for an invertible matrix `A`. -/
def rescaleWeights {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (i : Fin D) (hi : i.val + 1 < D)
    (A : Matrix.GeneralLinearGroup (Fin (dims (i.val + 1))) ℝ) : WeightTuple D dims :=
  fun k ↦
    if h1 : k.val = i.val then
      (congrArg (fun t ↦ Matrix (Fin (dims (t + 1))) (Fin (dims t)) ℝ) h1.symm) ▸
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (dims (i.val + 1))) ℝ).val * W i)
    else if h2 : k.val = i.val + 1 then
      (congrArg (fun t ↦ Matrix (Fin (dims (t + 1))) (Fin (dims t)) ℝ) h2.symm) ▸
        (W ⟨i.val + 1, hi⟩ * A.val)
    else
      W k

/-- Matrix rescaling symmetry leaves the end-to-end linear map invariant (Section 3.1). -/
theorem networkMap_rescaleWeights {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (i : Fin D) (hi : i.val + 1 < D)
    (A : Matrix.GeneralLinearGroup (Fin (dims (i.val + 1))) ℝ) :
    networkMap (rescaleWeights W i hi A) = networkMap W := by
  have h1 : rescaleWeights W i hi A i =
      (A⁻¹ : Matrix.GeneralLinearGroup (Fin (dims (i.val + 1))) ℝ).val * W i := by
    simp [rescaleWeights]
  have h2 : rescaleWeights W i hi A ⟨i.val + 1, hi⟩ = W ⟨i.val + 1, hi⟩ * A.val := by
    simp [rescaleWeights]
  have hpref : prefixProdAux (rescaleWeights W i hi A) i.val (Nat.le_of_lt i.isLt) =
      prefixProdAux W i.val (Nat.le_of_lt i.isLt) := by
    apply prefixProdAux_congr
    intro j hj
    have hne1 : j.val ≠ i.val := by omega
    have hne2 : j.val ≠ i.val + 1 := by omega
    simp [rescaleWeights, hne1, hne2]
  have hsuff : suffixProdAux (rescaleWeights W i hi A) (i.val + 2) hi =
      suffixProdAux W (i.val + 2) hi := by
    apply suffixProdAux_congr
    intro j hj
    have hne1 : j.val ≠ i.val := by omega
    have hne2 : j.val ≠ i.val + 1 := by omega
    simp [rescaleWeights, hne1, hne2]
  have hL := suffixProdAux_mul_prefixProdAux (rescaleWeights W i hi A) (i.val + 2) hi
  have hR := suffixProdAux_mul_prefixProdAux W (i.val + 2) hi
  rw [← hL, ← hR, hsuff]
  congr 1
  simp only [prefixProdAux_succ, h2, h1, hpref]
  have hAA : A.val * (A⁻¹ : Matrix.GeneralLinearGroup (Fin (dims (i.val + 1))) ℝ).val = 1 := by
    exact_mod_cast Units.mul_inv A
  calc
    W ⟨i.val + 1, hi⟩ * A.val *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (dims (i.val + 1))) ℝ).val * W i *
          prefixProdAux W i.val (Nat.le_of_lt i.isLt))
      = W ⟨i.val + 1, hi⟩ *
          (A.val * (A⁻¹ : Matrix.GeneralLinearGroup (Fin (dims (i.val + 1))) ℝ).val) *
          (W i * prefixProdAux W i.val (Nat.le_of_lt i.isLt)) := by
            simp only [Matrix.mul_assoc]
    _ = W ⟨i.val + 1, hi⟩ * (W i * prefixProdAux W i.val (Nat.le_of_lt i.isLt)) := by
            rw [hAA, Matrix.mul_one]

/-! ### Loss functions, Hessian, sharpness, and spectral extrema -/

/-- Per-sample MSE loss `ℓ(x, y, θ) = (1/2) ‖y - f(θ, x)‖²` on `EuclideanSpace ℝ (Fin d_y)`. -/
noncomputable def mseLoss {Θ X : Type*} {d_y : ℕ} (f : Θ → X → EuclideanSpace ℝ (Fin d_y))
    (x : X) (y : EuclideanSpace ℝ (Fin d_y)) (θ : Θ) : ℝ :=
  (1 / 2 : ℝ) * ‖y - f θ x‖ ^ 2

lemma mseLoss_def {Θ X : Type*} {d_y : ℕ} (f : Θ → X → EuclideanSpace ℝ (Fin d_y))
    (x : X) (y : EuclideanSpace ℝ (Fin d_y)) (θ : Θ) :
    mseLoss f x y θ = (1 / 2 : ℝ) * ‖y - f θ x‖ ^ 2 := by rfl

/-- Deep linear network per-sample MSE loss `ℓ(x, y, W) = (1/2) ‖y - W_D ⋯ W_1 x‖²`. -/
noncomputable def linearNetLoss {D : ℕ} {dims : ℕ → ℕ}
    (x : EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin (dims D)))
    (W : WeightTuple D dims) : ℝ :=
  mseLoss (fun W' x' ↦ (networkMap W').toEuclideanLin x') x y W

lemma linearNetLoss_def {D : ℕ} {dims : ℕ → ℕ}
    (x : EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin (dims D)))
    (W : WeightTuple D dims) :
    linearNetLoss x y W = (1 / 2 : ℝ) * ‖y - (networkMap W).toEuclideanLin x‖ ^ 2 := by rfl

/-- Canonical Hessian matrix `∇² L(θ)` of a scalar function `L : EuclideanSpace ℝ (Fin p) → ℝ`,
with `(i, j)` entry `D_j (D_i L)(θ)` defined via Mathlib's Fréchet derivative `fderiv`. -/
noncomputable def hessianMatrix {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun u ↦ fderiv ℝ L u (EuclideanSpace.single i 1)) θ (EuclideanSpace.single j 1)

lemma hessianMatrix_apply {p : ℕ} (L : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    hessianMatrix L θ i j =
      fderiv ℝ (fun u ↦ fderiv ℝ L u (EuclideanSpace.single i 1)) θ
        (EuclideanSpace.single j 1) := by rfl

/-- Sharpness `T(θ) := Tr(H)` defined as the trace of a Hessian matrix (Definition 1). -/
def sharpness {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  H.trace

@[simp]
lemma sharpness_eq_trace {p : ℕ} (H : Matrix (Fin p) (Fin p) ℝ) :
    sharpness H = H.trace := by rfl

/-- Largest eigenvalue `λ_max(M)` of a real symmetric matrix `M` of positive dimension `n`. -/
noncomputable def maxEig {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues

/-- Smallest eigenvalue `λ_min(M)` of a real symmetric matrix `M` of positive dimension `n`. -/
noncomputable def minEig {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues

/-- Spectral condition number `κ(M) = λ_max(M) / λ_min(M)` of a real symmetric matrix `M`. -/
noncomputable def condNum {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : ℝ :=
  maxEig hM / minEig hM

lemma condNum_def {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    condNum hM = maxEig hM / minEig hM := by rfl

lemma eigenvalue_le_maxEig {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (i : Fin n) :
    hM.eigenvalues i ≤ maxEig hM :=
  Finset.le_sup' hM.eigenvalues (Finset.mem_univ i)

lemma minEig_le_eigenvalue {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (i : Fin n) :
    minEig hM ≤ hM.eigenvalues i :=
  Finset.inf'_le hM.eigenvalues (Finset.mem_univ i)

lemma exists_eigenvalue_eq_maxEig {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    ∃ i : Fin n, hM.eigenvalues i = maxEig hM := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hM.eigenvalues
  exact ⟨i, hi.symm⟩

lemma exists_eigenvalue_eq_minEig {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    ∃ i : Fin n, hM.eigenvalues i = minEig hM := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hM.eigenvalues
  exact ⟨i, hi.symm⟩

lemma minEig_le_maxEig {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    minEig hM ≤ maxEig hM := by
  obtain ⟨i⟩ := Finset.univ_nonempty (α := Fin n)
  exact le_trans (minEig_le_eigenvalue hM i) (eigenvalue_le_maxEig hM i)

lemma minEig_pos_of_posDef {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    0 < minEig hM.isHermitian := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_minEig hM.isHermitian
  rw [← hi]
  exact hM.eigenvalues_pos i

lemma maxEig_pos_of_posDef {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    0 < maxEig hM.isHermitian :=
  lt_of_lt_of_le (minEig_pos_of_posDef hM) (minEig_le_maxEig hM.isHermitian)

lemma one_le_condNum_of_posDef {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    1 ≤ condNum hM.isHermitian := by
  rw [condNum_def, one_le_div (minEig_pos_of_posDef hM)]
  exact minEig_le_maxEig hM.isHermitian

/-- Trace–spectral-radius inequalities `T / d ≤ λ_max(H) ≤ T` for any positive semidefinite
Hessian `H ∈ ℝ^(d × d)` (eq. 234 of `main.tex`). -/
theorem sharpness_bounds_maxEig {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) :
    sharpness H / (d : ℝ) ≤ maxEig hH.isHermitian ∧
      maxEig hH.isHermitian ≤ sharpness H := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have htr : sharpness H = ∑ i : Fin d, hH.isHermitian.eigenvalues i := by
    rw [sharpness_eq_trace]
    simpa using hH.isHermitian.trace_eq_sum_eigenvalues
  constructor
  · rw [div_le_iff₀ hd_pos, htr]
    calc
      ∑ i : Fin d, hH.isHermitian.eigenvalues i
        ≤ ∑ _i : Fin d, maxEig hH.isHermitian :=
          Finset.sum_le_sum fun i _ ↦ eigenvalue_le_maxEig hH.isHermitian i
      _ = maxEig hH.isHermitian * (d : ℝ) := by
          simp [mul_comm]
  · obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_maxEig hH.isHermitian
    rw [htr, ← hi₀]
    exact Finset.single_le_sum (fun i _ ↦ hH.eigenvalues_nonneg i) (Finset.mem_univ i₀)

/-! ### Deep linear network sharpness, fluctuation, and Hessian quadratic form -/

/-- Closed-form Hessian trace sharpness of a `D`-layer linear network with input covariance `Sx`:
`T(W) = ∑_{k=1}^D Tr(A_kᵀ A_k) Tr(B_k Sx B_kᵀ)` (eq. 634 / 678). -/
def linearNetSharpness {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) : ℝ :=
  ∑ k : Fin D,
    ((suffixProd W k)ᵀ * suffixProd W k).trace *
      (prefixProd W k * Sx * (prefixProd W k)ᵀ).trace

lemma linearNetSharpness_def {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) :
    linearNetSharpness W Sx =
      ∑ k : Fin D,
        ((suffixProd W k)ᵀ * suffixProd W k).trace *
          (prefixProd W k * Sx * (prefixProd W k)ᵀ).trace := by rfl

/-- Gradient fluctuation functional at a global minimum (`W_D ⋯ W_1 = V`) of a `D`-layer linear
network with input covariance `Sx` and label-noise covariance `Seps`:
`S(W) = ∑_{k=1}^D Tr(A_kᵀ Seps A_k) Tr(B_k Sx B_kᵀ)`. -/
def linearNetFluctuation {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ) : ℝ :=
  ∑ k : Fin D,
    ((suffixProd W k)ᵀ * Seps * suffixProd W k).trace *
      (prefixProd W k * Sx * (prefixProd W k)ᵀ).trace

lemma linearNetFluctuation_def {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ) :
    linearNetFluctuation W Sx Seps =
      ∑ k : Fin D,
        ((suffixProd W k)ᵀ * Seps * suffixProd W k).trace *
          (prefixProd W k * Sx * (prefixProd W k)ᵀ).trace := by rfl

/-- Hessian quadratic form `Δᵀ H(W) Δ = ‖∑_k A_k Δ_k B_k √Sx‖_F²` of a deep linear network at a
global minimum (eq. 901). -/
noncomputable def hessianQuadForm {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) (Δ : WeightTuple D dims) : ℝ :=
  let J : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ :=
    ∑ k : Fin D, suffixProd W k * Δ k * prefixProd W k * CFC.sqrt Sx
  (Jᵀ * J).trace

lemma hessianQuadForm_def {D : ℕ} {dims : ℕ → ℕ} (W : WeightTuple D dims)
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ) (Δ : WeightTuple D dims) :
    hessianQuadForm W Sx Δ =
      let J : Matrix (Fin (dims D)) (Fin (dims 0)) ℝ :=
        ∑ k : Fin D, suffixProd W k * Δ k * prefixProd W k * CFC.sqrt Sx
      (Jᵀ * J).trace := by rfl

/-- Frobenius norm squared `‖Δ‖_F² = ∑_k Tr(Δ_kᵀ Δ_k)` of a weight perturbation `Δ`. -/
def weightNormSq {D : ℕ} {dims : ℕ → ℕ} (Δ : WeightTuple D dims) : ℝ :=
  ∑ k : Fin D, ((Δ k)ᵀ * Δ k).trace

lemma weightNormSq_def {D : ℕ} {dims : ℕ → ℕ} (Δ : WeightTuple D dims) :
    weightNormSq Δ = ∑ k : Fin D, ((Δ k)ᵀ * Δ k).trace := by rfl

/-! ### Closed-form SGD and minimal sharpness formulas (Theorem 1) -/

/-- Effective whitened teacher matrix `V' = √Seps V √Sx` (Section 3.4). -/
noncomputable def effectiveTeacher {d_x d_y : ℕ} (V : Matrix (Fin d_y) (Fin d_x) ℝ)
    (Sx : Matrix (Fin d_x) (Fin d_x) ℝ) (Seps : Matrix (Fin d_y) (Fin d_y) ℝ) :
    Matrix (Fin d_y) (Fin d_x) ℝ :=
  CFC.sqrt Seps * V * CFC.sqrt Sx

lemma effectiveTeacher_def {d_x d_y : ℕ} (V : Matrix (Fin d_y) (Fin d_x) ℝ)
    (Sx : Matrix (Fin d_x) (Fin d_x) ℝ) (Seps : Matrix (Fin d_y) (Fin d_y) ℝ) :
    effectiveTeacher V Sx Seps = CFC.sqrt Seps * V * CFC.sqrt Sx := by rfl

/-- Closed-form sharpness `T(θ)` at the minimal-fluctuation (SGD) global minimum of a `D`-layer
linear network (eq. 323 of Theorem 1). Uses the basis-independent identities `Tr S = ‖V'‖_*`
and `L S Lᵀ = √(V' V'ᵀ)`. -/
noncomputable def sgdSharpnessFormula (D : ℕ) {d_x d_y : ℕ}
    (V : Matrix (Fin d_y) (Fin d_x) ℝ)
    (Sx : Matrix (Fin d_x) (Fin d_x) ℝ) (Seps : Matrix (Fin d_y) (Fin d_y) ℝ) : ℝ :=
  let V' := effectiveTeacher V Sx Seps
  let s := Matrix.nuclearNorm V'
  let trEps := Seps.trace
  let trX := Sx.trace
  let LSLt := CFC.sqrt (V' * V'ᵀ)
  ((D : ℝ) - 1) * s ^ (((D : ℝ) - 2) / (D : ℝ)) * (trEps * trX) ^ ((1 : ℝ) / (D : ℝ)) *
      (Seps⁻¹ * LSLt).trace +
    (d_y : ℝ) * s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
      (trX ^ ((1 : ℝ) / (D : ℝ)) / trEps ^ (((D : ℝ) - 1) / (D : ℝ)))

lemma sgdSharpnessFormula_def (D : ℕ) {d_x d_y : ℕ}
    (V : Matrix (Fin d_y) (Fin d_x) ℝ)
    (Sx : Matrix (Fin d_x) (Fin d_x) ℝ) (Seps : Matrix (Fin d_y) (Fin d_y) ℝ) :
    sgdSharpnessFormula D V Sx Seps =
      let V' := effectiveTeacher V Sx Seps
      let s := Matrix.nuclearNorm V'
      let trEps := Seps.trace
      let trX := Sx.trace
      let LSLt := CFC.sqrt (V' * V'ᵀ)
      ((D : ℝ) - 1) * s ^ (((D : ℝ) - 2) / (D : ℝ)) * (trEps * trX) ^ ((1 : ℝ) / (D : ℝ)) *
          (Seps⁻¹ * LSLt).trace +
        (d_y : ℝ) * s ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
          (trX ^ ((1 : ℝ) / (D : ℝ)) / trEps ^ (((D : ℝ) - 1) / (D : ℝ))) := by rfl

/-- Closed-form minimal sharpness `T_min = D (Tr Ŝ)^{2(D-1)/D} (d_y Tr Sx)^{1/D}` among all
global minima of a `D`-layer linear network (eq. 329 of Theorem 1). -/
noncomputable def minSharpnessFormula (D : ℕ) {d_x d_y : ℕ}
    (V : Matrix (Fin d_y) (Fin d_x) ℝ) (Sx : Matrix (Fin d_x) (Fin d_x) ℝ) : ℝ :=
  (D : ℝ) * (Matrix.nuclearNorm (V * CFC.sqrt Sx)) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
    ((d_y : ℝ) * Sx.trace) ^ ((1 : ℝ) / (D : ℝ))

lemma minSharpnessFormula_def (D : ℕ) {d_x d_y : ℕ}
    (V : Matrix (Fin d_y) (Fin d_x) ℝ) (Sx : Matrix (Fin d_x) (Fin d_x) ℝ) :
    minSharpnessFormula D V Sx =
      (D : ℝ) * (Matrix.nuclearNorm (V * CFC.sqrt Sx)) ^ (2 * ((D : ℝ) - 1) / (D : ℝ)) *
        ((d_y : ℝ) * Sx.trace) ^ ((1 : ℝ) / (D : ℝ)) := by rfl

/-! ### Balanced optimal weight constructions (Lemmas 3 and 4) -/

/-- Row-dimension cast for matrices along a natural-number equality. -/
def castRows {m₁ m₂ n : ℕ} (h : m₁ = m₂) (A : Matrix (Fin m₁) (Fin n) ℝ) :
    Matrix (Fin m₂) (Fin n) ℝ :=
  h ▸ A

/-- Column-dimension cast for matrices along a natural-number equality. -/
def castCols {m n₁ n₂ : ℕ} (h : n₁ = n₂) (A : Matrix (Fin m) (Fin n₁) ℝ) :
    Matrix (Fin m) (Fin n₂) ℝ :=
  h ▸ A

@[simp]
lemma castRows_rfl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    castRows rfl A = A := by rfl

@[simp]
lemma castCols_rfl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    castCols rfl A = A := by rfl

@[simp]
lemma castRows_castRows {m₁ m₂ m₃ n : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃)
    (A : Matrix (Fin m₁) (Fin n) ℝ) :
    castRows h₂ (castRows h₁ A) = castRows (h₁.trans h₂) A := by
  subst h₁; subst h₂; rfl

@[simp]
lemma castCols_castCols {m n₁ n₂ n₃ : ℕ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃)
    (A : Matrix (Fin m) (Fin n₁) ℝ) :
    castCols h₂ (castCols h₁ A) = castCols (h₁.trans h₂) A := by
  subst h₁; subst h₂; rfl

/-- Canonical balanced `D`-layer factorization (`D ≥ 2`) with left/right boundary weights `cL, cR`,
singular value triple `(L, σ, R)`, and hidden orthonormal frames `U k : ℝ^(dims k × r)` for
`1 ≤ k < D`. Specializes to the minimal-sharpness weights (`eq:min_sharpness_solution`) and the
minimal-fluctuation SGD weights (`eq:solution`). -/
noncomputable def balancedWeights {D r : ℕ} (_hD : 2 ≤ D) {dims : ℕ → ℕ}
    (cL cR : ℝ)
    (L : Matrix (Fin (dims D)) (Fin r) ℝ)
    (σ : Fin r → ℝ)
    (R : Matrix (Fin r) (Fin (dims 0)) ℝ)
    (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin r) ℝ) :
    WeightTuple D dims :=
  let s : ℝ := ∑ i : Fin r, σ i
  let cLast : ℝ :=
    s ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) * cL ^ (((D : ℝ) - 1) / (2 * (D : ℝ))) *
      cR ^ (-(1 : ℝ) / (2 * (D : ℝ)))
  let cMid : ℝ :=
    s ^ ((1 : ℝ) / (D : ℝ)) * (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))
  let cFirst : ℝ :=
    s ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) * cL ^ (-(1 : ℝ) / (2 * (D : ℝ))) *
      cR ^ (((D : ℝ) - 1) / (2 * (D : ℝ)))
  fun k ↦
    if h0 : k.val = 0 then
      castCols (congrArg dims h0.symm)
        (castRows (congrArg dims (by omega : 1 = k.val + 1))
          (cFirst • (U 1 * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * R)))
    else if hlast : k.val + 1 = D then
      castRows (congrArg dims hlast.symm)
        (cLast • (L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * (U k.val)ᵀ))
    else
      cMid • (U (k.val + 1) * (U k.val)ᵀ)

/-- Rescale the input layer on the right by `Q` and output layer on the left by `P`. -/
def transformBoundaryWeights {D : ℕ} (_hD : 2 ≤ D) {dims : ℕ → ℕ}
    (P : Matrix (Fin (dims D)) (Fin (dims D)) ℝ)
    (Q : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (W : WeightTuple D dims) : WeightTuple D dims :=
  fun k ↦
    if h0 : k.val = 0 then
      castCols (congrArg dims h0.symm) (castCols (congrArg dims h0) (W k) * Q)
    else if hlast : k.val + 1 = D then
      castRows (congrArg dims hlast.symm) (P * castRows (congrArg dims hlast) (W k))
    else
      W k

/-- Explicit minimal-sharpness weight tuple (`eq:min_sharpness_solution`, Lemma 3) built from an
SVD `V √Sx = L diag(σ) R` and hidden orthonormal frames `U`. -/
noncomputable def minSharpnessWeights {D r : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (L : Matrix (Fin (dims D)) (Fin r) ℝ)
    (σ : Fin r → ℝ)
    (R : Matrix (Fin r) (Fin (dims 0)) ℝ)
    (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin r) ℝ) :
    WeightTuple D dims :=
  transformBoundaryWeights hD 1 (CFC.sqrt Sx)⁻¹
    (balancedWeights hD (dims D : ℝ) Sx.trace L σ R U)

/-- Explicit minimal-fluctuation SGD weight tuple (`eq:solution`, Lemma 4) built from an SVD
`√Seps V √Sx = L diag(σ) R` and hidden orthonormal frames `U`. -/
noncomputable def sgdSolutionWeights {D r : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ)
    (L : Matrix (Fin (dims D)) (Fin r) ℝ)
    (σ : Fin r → ℝ)
    (R : Matrix (Fin r) (Fin (dims 0)) ℝ)
    (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin r) ℝ) :
    WeightTuple D dims :=
  transformBoundaryWeights hD (CFC.sqrt Seps)⁻¹ (CFC.sqrt Sx)⁻¹
    (balancedWeights hD Seps.trace Sx.trace L σ R U)

lemma balancedWeights_zero {D r : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (cL cR : ℝ) (L : Matrix (Fin (dims D)) (Fin r) ℝ) (σ : Fin r → ℝ)
    (R : Matrix (Fin r) (Fin (dims 0)) ℝ)
    (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin r) ℝ) :
    balancedWeights hD cL cR L σ R U ⟨0, by omega⟩ =
      ((∑ i : Fin r, σ i) ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) *
        cL ^ (-(1 : ℝ) / (2 * (D : ℝ))) *
        cR ^ (((D : ℝ) - 1) / (2 * (D : ℝ)))) •
        (U 1 * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * R) := by
  simp [balancedWeights]

lemma balancedWeights_mid {D r : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (cL cR : ℝ) (L : Matrix (Fin (dims D)) (Fin r) ℝ) (σ : Fin r → ℝ)
    (R : Matrix (Fin r) (Fin (dims 0)) ℝ)
    (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin r) ℝ)
    (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < D) :
    balancedWeights hD cL cR L σ R U ⟨k, by omega⟩ =
      ((∑ i : Fin r, σ i) ^ ((1 : ℝ) / (D : ℝ)) *
        (cL * cR) ^ (-(1 : ℝ) / (2 * (D : ℝ)))) •
        (U (k + 1) * (U k)ᵀ) := by
  have h0 : k ≠ 0 := by omega
  have h1 : k + 1 ≠ D := by omega
  simp [balancedWeights, h0, h1]

lemma balancedWeights_last {D r : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (cL cR : ℝ) (L : Matrix (Fin (dims D)) (Fin r) ℝ) (σ : Fin r → ℝ)
    (R : Matrix (Fin r) (Fin (dims 0)) ℝ)
    (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin r) ℝ) :
    castRows (congrArg dims (Nat.sub_add_cancel (by omega : 1 ≤ D)))
      (balancedWeights hD cL cR L σ R U ⟨D - 1, by omega⟩) =
      ((∑ i : Fin r, σ i) ^ (-((D : ℝ) - 2) / (2 * (D : ℝ))) *
        cL ^ (((D : ℝ) - 1) / (2 * (D : ℝ))) *
        cR ^ (-(1 : ℝ) / (2 * (D : ℝ)))) •
        (L * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * (U (D - 1))ᵀ) := by
  have h0 : D - 1 ≠ 0 := by omega
  have h1 : D - 1 + 1 = D := by omega
  simp [balancedWeights, h0, h1]

lemma transformBoundaryWeights_zero {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (P : Matrix (Fin (dims D)) (Fin (dims D)) ℝ)
    (Q : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (W : WeightTuple D dims) :
    transformBoundaryWeights hD P Q W ⟨0, by omega⟩ = W ⟨0, by omega⟩ * Q := by
  simp [transformBoundaryWeights]

lemma transformBoundaryWeights_mid {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (P : Matrix (Fin (dims D)) (Fin (dims D)) ℝ)
    (Q : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (W : WeightTuple D dims) (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < D) :
    transformBoundaryWeights hD P Q W ⟨k, by omega⟩ = W ⟨k, by omega⟩ := by
  have h0 : k ≠ 0 := by omega
  have h1 : k + 1 ≠ D := by omega
  simp [transformBoundaryWeights, h0, h1]

lemma transformBoundaryWeights_last {D : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (P : Matrix (Fin (dims D)) (Fin (dims D)) ℝ)
    (Q : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (W : WeightTuple D dims) :
    castRows (congrArg dims (Nat.sub_add_cancel (by omega : 1 ≤ D)))
      (transformBoundaryWeights hD P Q W ⟨D - 1, by omega⟩) =
      P * castRows (congrArg dims (Nat.sub_add_cancel (by omega : 1 ≤ D)))
        (W ⟨D - 1, by omega⟩) := by
  have h0 : D - 1 ≠ 0 := by omega
  have h1 : D - 1 + 1 = D := by omega
  simp [transformBoundaryWeights, h0, h1]

lemma minSharpnessWeights_def {D r : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (L : Matrix (Fin (dims D)) (Fin r) ℝ) (σ : Fin r → ℝ)
    (R : Matrix (Fin r) (Fin (dims 0)) ℝ)
    (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin r) ℝ) :
    minSharpnessWeights hD Sx L σ R U =
      transformBoundaryWeights hD 1 (CFC.sqrt Sx)⁻¹
        (balancedWeights hD (dims D : ℝ) Sx.trace L σ R U) := by rfl

lemma sgdSolutionWeights_def {D r : ℕ} (hD : 2 ≤ D) {dims : ℕ → ℕ}
    (Sx : Matrix (Fin (dims 0)) (Fin (dims 0)) ℝ)
    (Seps : Matrix (Fin (dims D)) (Fin (dims D)) ℝ)
    (L : Matrix (Fin (dims D)) (Fin r) ℝ) (σ : Fin r → ℝ)
    (R : Matrix (Fin r) (Fin (dims 0)) ℝ)
    (U : (k : ℕ) → Matrix (Fin (dims k)) (Fin r) ℝ) :
    sgdSolutionWeights hD Sx Seps L σ R U =
      transformBoundaryWeights hD (CFC.sqrt Seps)⁻¹ (CFC.sqrt Sx)⁻¹
        (balancedWeights hD Seps.trace Sx.trace L σ R U) := by rfl

end Papers.arxiv_2602_05065

end
